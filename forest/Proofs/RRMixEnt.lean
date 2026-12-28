import Proofs.RRBase

/-! Entropy along the single-site chain. One step loses at least the mean conditional
entropy of the redrawn site, so tensorization gives geometric decay. The last result
is the comparison of the ℓ¹ distance with entropy, with constant 4. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.Mix

open Forest.Low (op redraw_nn redraw_row redraw_bal op_steps op_steps_succ op_steps_zero Chain)

variable {n q : ℕ}

theorem single_chain {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {S : Finset (Fin n)} (hS : S.Nonempty) : Chain W (single W S) where
  nn := hW
  pos := hm
  knn x y := div_nonneg (sum_nonneg fun i _ => redraw_nn hW {i} x y) (Nat.cast_nonneg _)
  row x hx := by
    have hk : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    simp only [single, ← sum_div]
    rw [sum_comm, sum_congr rfl fun i _ => redraw_row hW {i} hx]
    simp [hk]
  bal x y := by
    simp only [single, ← mul_div_assoc, mul_sum]
    rw [sum_congr rfl fun i _ => redraw_bal {i} x y]

theorem op_single (W : Weight n q) (S : Finset (Fin n)) (f : Weight n q) (x : Coloring n q) :
    op (single W S) f x = (∑ i ∈ S, av W {i} f x) / S.card := by
  simp only [op, single, av, sum_div, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem expect_sum {ι : Type} (W : Weight n q) (S : Finset ι) (f : ι → Weight n q) :
    expect W (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, expect W (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_div (W : Weight n q) (f : Weight n q) (c : ℝ) :
    expect W (fun x => f x / c) = expect W f / c := by
  simp only [expect, sum_div, mul_div_assoc]

theorem expect_single {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {S : Finset (Fin n)} (hS : S.Nonempty) (f : Weight n q) :
    expect W (op (single W S) f) = expect W f := by
  rw [expect_eq, expect_eq, (single_chain hW hm hS).invariant]

theorem entropy_step {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {S : Finset (Fin n)} (hS : S.Nonempty) {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    entropy W (op (single W S) f) ≤ entropy W f - (∑ i ∈ S, En W {i} f) / S.card := by
  have hk : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : expect W (fun x => xlog (op (single W S) f x)) ≤
      expect W (fun x => (∑ i ∈ S, xlog (av W {i} f x)) / S.card) := by
    refine expect_mono hW fun x _ => ?_
    have := Real.convexOn_mul_log.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
      (p := fun i => av W {i} f x) (fun _ _ => inv_nonneg.mpr hk.le)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
      (fun i _ => av_nn hW {i} hf x)
    simp only [smul_eq_mul, ← mul_sum] at this
    rw [op_single, div_eq_inv_mul, div_eq_inv_mul]
    exact this
  rw [expect_div, expect_sum] at h1
  have h2 : ∑ i ∈ S, expect W (fun x => xlog (av W {i} f x)) =
      S.card * expect W (fun x => xlog (f x)) - ∑ i ∈ S, En W {i} f := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i _ => by unfold En; ring
  rw [h2, sub_div, mul_div_cancel_left₀ _ hk.ne'] at h1
  unfold entropy
  rw [expect_single hW hm hS]
  linarith

theorem entropy_nonneg {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) : 0 ≤ entropy W f := by
  have := Real.convexOn_mul_log.map_sum_le (t := univ) (w := fun y => prob W y)
    (p := f) (fun y _ => div_nonneg (hW y) hm.le)
    (by simp only [prob, ← sum_div]; exact div_self hm.ne') (fun y _ => hf y)
  simp only [smul_eq_mul] at this
  exact sub_nonneg.mpr this

theorem op_nn {K : Transition n q} (hK : ∀ x y, 0 ≤ K x y) {f : Weight n q}
    (hf : ∀ x, 0 ≤ f x) (x : Coloring n q) : 0 ≤ op K f x :=
  sum_nonneg fun y _ => mul_nonneg (hK x y) (hf y)

/-- Geometric decay of entropy. -/
theorem entropy_decay {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {S : Finset (Fin n)} (hS : S.Nonempty) {C : ℝ} (hC : 1 ≤ C) (ht : tensorizes W S C)
    (t : ℕ) {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    entropy W (op (steps (single W S) t) f) ≤
      Real.exp (-(t / (C * S.card))) * entropy W f := by
  have hk : (1:ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hCk : 0 < C * S.card := by positivity
  have one : ∀ g : Weight n q, (∀ x, 0 ≤ g x) →
      entropy W (op (single W S) g) ≤ Real.exp (-(1 / (C * S.card))) * entropy W g := by
    intro g hg
    have h1 := entropy_step hW hm hS hg
    have h2 := ht g hg
    simp only [siteEntropy_eq hW] at h2
    have h3 : entropy W g / (C * S.card) ≤ (∑ i ∈ S, En W {i} g) / S.card := by
      rw [div_le_div_iff₀ hCk (by linarith)]
      nlinarith
    have h4 := Real.add_one_le_exp (-(1 / (C * S.card)))
    have h5 := mul_le_mul_of_nonneg_right h4 (entropy_nonneg hW hm hg)
    calc _ ≤ entropy W g - entropy W g / (C * S.card) := by linarith
      _ = (-(1 / (C * S.card)) + 1) * entropy W g := by ring
      _ ≤ _ := h5
  induction t generalizing f with
  | zero => rw [op_steps_zero]; simp
  | succ t ih =>
    rw [op_steps_succ]
    refine (ih (op_nn (single_chain hW hm hS).knn hf)).trans ?_
    refine (mul_le_mul_of_nonneg_left (one f hf) (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

/-- Weak form of Pinsker's inequality. -/
theorem pinsker {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (hm : 0 < mass W)
    {g : Weight n q} (hg : ∀ x, 0 ≤ g x) (h1 : expect W g = 1) :
    (expect W fun x => |g x - 1|)^2 ≤ 4 * entropy W g := by
  have hp : ∀ x, 0 ≤ prob W x := fun x => div_nonneg (hW x) hm.le
  have hp1 : ∑ x, prob W x = 1 := by
    simp only [prob, ← sum_div]; exact div_self hm.ne'
  set s := ∑ x, prob W x * √(g x) with hs
  have hg1 : ∑ x, prob W x * g x = 1 := h1
  have e1 : ∑ x, prob W x * (√(g x) - 1)^2 = 2 - 2 * s := by
    have : ∀ x, prob W x * (√(g x) - 1)^2 =
        prob W x * g x - 2 * (prob W x * √(g x)) + prob W x := fun x => by
      have := Real.sq_sqrt (hg x)
      linear_combination prob W x * this
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hg1, hp1]
    rw [← hs]; ring
  have e2 : ∑ x, prob W x * (√(g x) + 1)^2 = 2 + 2 * s := by
    have : ∀ x, prob W x * (√(g x) + 1)^2 =
        prob W x * g x + 2 * (prob W x * √(g x)) + prob W x := fun x => by
      have := Real.sq_sqrt (hg x)
      linear_combination prob W x * this
    simp only [this, sum_add_distrib, ← mul_sum, hg1, hp1]
    rw [← hs]; ring
  have hs0 : 0 ≤ 2 - 2 * s := by
    rw [← e1]; exact sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  have cs : (expect W fun x => |g x - 1|)^2 ≤ (2 - 2 * s) * (2 + 2 * s) := by
    rw [← e1, ← e2]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun x _ => mul_nonneg (hp x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hp x) (sq_nonneg _)) (fun x _ => le_of_eq ?_)
    rw [mul_pow, sq_abs]
    have e : g x - 1 = (√(g x) - 1) * (√(g x) + 1) := by
      have := Real.sq_sqrt (hg x)
      linear_combination -this
    rw [e]; ring
  have he : 2 - 2 * s ≤ entropy W g := by
    have : entropy W g = ∑ x, prob W x * xlog (g x) := by
      unfold entropy; rw [h1]; simp [xlog, expect]
    have hpt : ∀ x, 2 * g x - 2 * √(g x) ≤ xlog (g x) := by
      intro x
      rcases (hg x).eq_or_lt with h | h
      · rw [← h]; simp [xlog]
      · have hr : 0 < √(g x) := Real.sqrt_pos.mpr h
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
        rw [Real.log_inv, Real.log_sqrt h.le] at hl
        have hq := Real.sq_sqrt (hg x)
        have h2 : g x * (√(g x))⁻¹ = √(g x) := by
          rw [← div_eq_mul_inv, div_eq_iff hr.ne', ← sq, hq]
        have := mul_le_mul_of_nonneg_left hl h.le
        unfold xlog
        nlinarith
    rw [this]
    calc 2 - 2 * s = ∑ x, prob W x * (2 * g x - 2 * √(g x)) := by
          have : ∀ x, prob W x * (2 * g x - 2 * √(g x)) =
            2 * (prob W x * g x) - 2 * (prob W x * √(g x)) := fun x => by ring
          simp only [this, sum_sub_distrib, ← mul_sum, hg1]
          rw [← hs]; ring
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hp x)
  nlinarith

end Forest.RR.Mix
