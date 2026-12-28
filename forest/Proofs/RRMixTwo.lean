import Proofs.RRMixCover

/-! The covered part of the law after the first phase, completed by the stationary law,
is a density with bounded logarithm. Entropy decay is applied to it in the second
phase. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.Mix

open Forest.Low (op redraw_nn redraw_row redraw_bal op_steps op_steps_succ op_steps_zero Chain)

variable {n q : ℕ}

theorem steps_rev {W : Weight n q} {P : Transition n q} (h : Chain W P) (t : ℕ)
    (x y : Coloring n q) : W x * steps P t x y = W y * steps P t y x := by
  have e := h.adj_iter t (ind x) (ind y)
  rw [← op_steps, ← op_steps] at e
  simp only [op_ind] at e
  simpa [ind] using e

theorem steps_add' (P : Transition n q) (s t : ℕ) (x y : Coloring n q) :
    steps P (s + t) x y = ∑ z, steps P s x z * steps P t z y := by
  rw [← op_ind (steps P (s+t)), op_steps, iterate_add_apply, ← op_steps, ← op_steps]
  change ∑ z, steps P s x z * op (steps P t) (ind y) z = _
  simp only [op_ind]

theorem entropy_bdd {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {f : Weight n q} (hf : ∀ x, 0 ≤ f x)
    (h1 : expect W f = 1) {M : ℝ} (hM : ∀ x, 0 < W x → f x ≤ M) :
    entropy W f ≤ Real.log M := by
  have h2 : expect W (fun x => xlog (f x)) ≤ expect W (fun x => f x * Real.log M) := by
    refine expect_mono hW fun x hx => ?_
    rcases (hf x).eq_or_lt with h | h
    · rw [← h]; simp [xlog]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (hM x hx)) h.le
  have h3 : expect W (fun x => f x * Real.log M) = Real.log M := by
    simp only [expect, ← mul_assoc, ← sum_mul]
    rw [show ∑ x, prob W x * f x = 1 from h1, one_mul]
  unfold entropy
  rw [h1]
  simp only [xlog, Real.log_one, mul_zero, sub_zero] at h2 ⊢
  linarith

theorem two_stage {W : Weight n q} {P : Transition n q} (h : Chain W P) {t₁ t₂ : ℕ}
    {x : Coloring n q} (hx : 0 < W x) {M ε D s : ℝ} (hM : 0 ≤ M) {r : Weight n q}
    (hr0 : ∀ y, 0 ≤ r y) (hr : ∑ y, r y ≤ ε)
    (hb : ∀ y, steps P t₁ x y ≤ M * prob W y + r y)
    (hD0 : 0 ≤ D)
    (hD : ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      entropy W (op (steps P t₂) f) ≤ D * entropy W f)
    (hs : 0 ≤ s) (hDs : 4 * (D * Real.log (M + 1)) ≤ s ^ 2) :
    ∑ y, |steps P (t₁ + t₂) x y - prob W y| ≤ 2 * ε + s := by
  set ρ := steps P t₁ x with hρ
  have hρ0 : ∀ y, 0 ≤ ρ y := h.steps_nn t₁ x
  let c : Weight n q := fun y => min (ρ y) (M * prob W y)
  have hc0 : ∀ y, 0 ≤ c y := fun y => le_min (hρ0 y) (mul_nonneg hM (h.prob_nn y))
  have hcρ : ∀ y, c y ≤ ρ y := fun y => min_le_left _ _
  have hcM : ∀ y, c y ≤ M * prob W y := fun y => min_le_right _ _
  have hcr : ∀ y, ρ y - c y ≤ r y := fun y => by
    have := hb y
    rcases min_choice (ρ y) (M * prob W y) with e | e
    · simp only [c, e, sub_self]; exact hr0 y
    · simp only [c, e]; linarith
  have hρ1 : ∑ y, ρ y = 1 := h.steps_row t₁ hx
  set e := 1 - ∑ y, c y with he
  have heq : e = ∑ y, (ρ y - c y) := by rw [sum_sub_distrib, hρ1]
  have he0 : 0 ≤ e := by
    rw [heq]; exact sum_nonneg fun y _ => sub_nonneg.mpr (hcρ y)
  have heε : e ≤ ε := by
    rw [heq]; exact (sum_le_sum fun y _ => hcr y).trans hr
  have he1 : e ≤ 1 := by
    have := sum_nonneg fun y (_ : y ∈ univ) => hc0 y
    linarith
  let f : Weight n q := fun y => c y / prob W y + e
  have hf0 : ∀ y, 0 ≤ f y := fun y => add_nonneg (div_nonneg (hc0 y) (h.prob_nn y)) he0
  have hπf : ∀ y, prob W y * f y = c y + e * prob W y := by
    intro y
    simp only [f]
    by_cases hp : prob W y = 0
    · have : c y = 0 := le_antisymm (by simpa [hp] using hcM y) (hc0 y)
      rw [hp, this]; ring
    · field_simp
  have hf1 : expect W f = 1 := by
    simp only [expect, hπf, sum_add_distrib, ← mul_sum, h.prob_sum]
    rw [he]; ring
  have hfM : ∀ y, 0 < W y → f y ≤ M + 1 := by
    intro y hy
    have hp : 0 < prob W y := div_pos hy h.pos
    exact add_le_add ((div_le_iff₀ hp).mpr (hcM y)) he1
  let g : Weight n q := op (steps P t₂) f
  have hg0 : ∀ y, 0 ≤ g y := op_nn (h.steps_nn t₂) hf0
  have hg1 : expect W g = 1 := by
    rw [expect_eq, h.invariant_steps, ← expect_eq, hf1]
  have hπg : ∀ y, prob W y * g y = ∑ z, (c z + e * prob W z) * steps P t₂ z y := by
    intro y
    simp only [g, op, mul_sum, ← hπf]
    refine sum_congr rfl fun z _ => ?_
    have := steps_rev h t₂ y z
    unfold prob
    linear_combination (f z / mass W) * this
  have hent : entropy W g ≤ D * Real.log (M + 1) :=
    (hD f hf0).trans (mul_le_mul_of_nonneg_left (entropy_bdd h.nn hf0 hf1 hfM) hD0)
  have hpin : expect W (fun y => |g y - 1|) ≤ s := by
    refine le_of_sq_le_sq ?_ hs
    exact (pinsker h.nn h.pos hg0 hg1).trans (le_trans (by linarith) hDs)
  have hdiff : ∀ y, steps P (t₁ + t₂) x y - prob W y =
      ∑ z, (ρ z - c z - e * prob W z) * steps P t₂ z y + prob W y * (g y - 1) := by
    intro y
    rw [mul_sub, hπg, steps_add', mul_one, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun z _ => by ring
  have hrowle : ∀ z, 0 < W z → ∑ y, steps P t₂ z y = 1 := fun z hz => h.steps_row t₂ hz
  have h1 : ∑ y, |∑ z, (ρ z - c z - e * prob W z) * steps P t₂ z y| ≤ 2 * e := by
    calc ∑ y, |∑ z, (ρ z - c z - e * prob W z) * steps P t₂ z y|
        ≤ ∑ y, ∑ z, (ρ z - c z + e * prob W z) * steps P t₂ z y := by
          refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
          rw [abs_mul, abs_of_nonneg (h.steps_nn t₂ z y)]
          refine mul_le_mul_of_nonneg_right ?_ (h.steps_nn t₂ z y)
          have a := hcρ z
          have b := mul_nonneg he0 (h.prob_nn z)
          rw [abs_le]; constructor <;> linarith
      _ = ∑ z, (ρ z - c z + e * prob W z) := by
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← mul_sum]
          rcases (h.nn z).eq_or_lt with hz | hz
          · have h1 : ρ z = 0 := by
              by_contra hc
              exact absurd (h.steps_keep hx hc) (by rw [← hz]; exact lt_irrefl 0)
            have h2 : c z = 0 := le_antisymm (h1 ▸ hcρ z) (hc0 z)
            simp [h1, h2, prob, ← hz]
          · rw [hrowle z hz, mul_one]
      _ = 2 * e := by
          rw [sum_add_distrib, ← heq, ← mul_sum, h.prob_sum]; ring
  calc ∑ y, |steps P (t₁ + t₂) x y - prob W y|
      ≤ ∑ y, (|∑ z, (ρ z - c z - e * prob W z) * steps P t₂ z y| +
          prob W y * |g y - 1|) := by
        refine sum_le_sum fun y _ => ?_
        rw [hdiff y]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (h.prob_nn y)]
    _ ≤ 2 * e + s := by rw [sum_add_distrib]; exact add_le_add h1 hpin
    _ ≤ 2 * ε + s := by linarith

end Forest.RR.Mix
