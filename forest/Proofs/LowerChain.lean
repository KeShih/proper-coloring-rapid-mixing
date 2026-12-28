import Targets.Mixing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Reversible finite chains on colorings. Powers, invariance, the growth of
even correlations and the comparison of two laws. No spectral theorem and no
variance bound for the stationary law are used. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Low

variable {n q : ℕ}

def op (K : Transition n q) (f : Weight n q) : Weight n q := fun x => ∑ y, K x y * f y

structure Chain (W : Weight n q) (K : Transition n q) : Prop where
  nn : ∀ x, 0 ≤ W x
  pos : 0 < mass W
  knn : ∀ x y, 0 ≤ K x y
  row : ∀ x, 0 < W x → ∑ y, K x y = 1
  bal : ∀ x y, W x * K x y = W y * K y x

theorem op_steps_succ (K : Transition n q) (t : ℕ) (f : Weight n q) :
    op (steps K (t+1)) f = op (steps K t) (op K f) := by
  funext x
  simp only [op, steps, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

theorem op_steps_zero (K : Transition n q) (f : Weight n q) :
    op (steps K 0) f = f := by
  funext x
  simp [op, steps]

theorem op_steps (K : Transition n q) (t : ℕ) (f : Weight n q) :
    op (steps K t) f = (op K)^[t] f := by
  induction t generalizing f with
  | zero => rw [op_steps_zero]; rfl
  | succ t ih => rw [op_steps_succ, ih, Function.iterate_succ_apply]

namespace Chain
variable {W : Weight n q} {K : Transition n q} (h : Chain W K)
include h

theorem keep {x y : Coloring n q} (hx : 0 < W x) (hk : K x y ≠ 0) : 0 < W y := by
  refine lt_of_le_of_ne (h.nn y) fun hy => ?_
  have := h.bal x y
  rw [← hy, zero_mul] at this
  exact (mul_ne_zero hx.ne' hk) this

theorem steps_nn (t : ℕ) (x y : Coloring n q) : 0 ≤ steps K t x y := by
  induction t generalizing y with
  | zero => simp only [steps]; split_ifs <;> norm_num
  | succ t ih => exact sum_nonneg fun z _ => mul_nonneg (ih z) (h.knn z y)

theorem steps_keep {t : ℕ} {x y : Coloring n q} (hx : 0 < W x)
    (hs : steps K t x y ≠ 0) : 0 < W y := by
  induction t generalizing y with
  | zero =>
    simp only [steps, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
    exact hs ▸ hx
  | succ t ih =>
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact h.keep (ih (left_ne_zero_of_mul hz)) (right_ne_zero_of_mul hz)

theorem steps_row (t : ℕ) {x : Coloring n q} (hx : 0 < W x) :
    ∑ y, steps K t x y = 1 := by
  induction t with
  | zero => simp [steps]
  | succ t ih =>
    simp only [steps]
    rw [sum_comm, ← ih]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    by_cases hz : steps K t x z = 0
    · rw [hz, zero_mul]
    · rw [h.row z (h.steps_keep hx hz), mul_one]

theorem adj (f g : Weight n q) :
    ∑ x, W x * (f x * op K g x) = ∑ x, W x * (op K f x * g x) := by
  simp only [op, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have := h.bal x y
  linear_combination (f x * g y) * this

theorem adj_iter (s : ℕ) (f g : Weight n q) :
    ∑ x, W x * (f x * (op K)^[s] g x) = ∑ x, W x * ((op K)^[s] f x * g x) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', h.adj, ih, Function.iterate_succ_apply]

theorem invariant (f : Weight n q) : ∑ x, W x * op K f x = ∑ x, W x * f x := by
  have := h.adj (fun _ => 1) f
  simp only [one_mul] at this
  rw [this]
  refine sum_congr rfl fun x _ => ?_
  rcases (h.nn x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · have : op K (fun _ => 1) x = 1 := by simpa [op] using h.row x hx
    rw [this, one_mul]

theorem invariant_steps (t : ℕ) (f : Weight n q) :
    ∑ x, W x * op (steps K t) f x = ∑ x, W x * f x := by
  induction t generalizing f with
  | zero => rw [op_steps_zero]
  | succ t ih => rw [op_steps_succ, ih, h.invariant]

theorem prob_nn (x : Coloring n q) : 0 ≤ prob W x := div_nonneg (h.nn x) h.pos.le

theorem prob_sum : ∑ x, prob W x = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self h.pos.ne'

theorem prob_invariant (y : Coloring n q) : ∑ x, prob W x * K x y = prob W y := by
  have := h.invariant (fun z => if z = y then 1 else 0)
  simp only [op, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
  unfold prob
  rw [← this, sum_div]
  exact sum_congr rfl fun x _ => by ring

theorem near_succ {δ : ℝ} {t : ℕ} (ht : near W K δ t) : near W K δ (t+1) := by
  intro x hx
  refine le_trans ?_ (ht x hx)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ y, |steps K (t+1) x y - prob W y|
      = ∑ y, |∑ z, (steps K t x z - prob W z) * K z y| := by
        refine sum_congr rfl fun y _ => ?_
        rw [← h.prob_invariant y]
        simp only [steps, sub_mul, sum_sub_distrib]
    _ ≤ ∑ y, ∑ z, |steps K t x z - prob W z| * K z y := by
        refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (h.knn z y)]
    _ = ∑ z, |steps K t x z - prob W z| * ∑ y, K z y := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ ≤ ∑ z, |steps K t x z - prob W z| := by
        refine sum_le_sum fun z _ => ?_
        rcases (h.nn z).eq_or_lt with hz | hz
        · have h1 : steps K t x z = 0 := by
            by_contra hc
            exact absurd (h.steps_keep hx hc) (by rw [← hz]; exact lt_irrefl 0)
          simp [h1, prob, ← hz]
        · rw [h.row z hz, mul_one]

theorem near_mono {δ : ℝ} {s t : ℕ} (hst : s ≤ t) (hs : near W K δ s) :
    near W K δ t := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact h.near_succ ih

/-- Even correlations of a finite family decay no faster than the first step suggests. -/
theorem even_growth {ι : Type} [Fintype ι] (g : ι → Weight n q) {r : ℝ} (hr : 0 ≤ r)
    (h1 : r * ∑ j, ∑ x, W x * (g j x * g j x) ≤ ∑ j, ∑ x, W x * (g j x * op K (g j) x))
    (s : ℕ) :
    r^(2*s) * ∑ j, ∑ x, W x * (g j x * g j x) ≤
      ∑ j, ∑ x, W x * (g j x * op (steps K (2*s)) (g j) x) := by
  let A : ℕ → ℝ := fun s => ∑ j, ∑ x, W x * ((op K)^[s] (g j) x * (op K)^[s] (g j) x)
  have hA0 : ∀ s, 0 ≤ A s := fun s => sum_nonneg fun j _ => sum_nonneg fun x _ =>
    mul_nonneg (h.nn x) (mul_self_nonneg _)
  have hev : ∀ s, ∑ j, ∑ x, W x * (g j x * op (steps K (2*s)) (g j) x) = A s := by
    intro s
    refine sum_congr rfl fun j _ => ?_
    rw [op_steps, two_mul, Function.iterate_add_apply, h.adj_iter]
  have cs : ∀ u v : ι → Weight n q,
      (∑ j, ∑ x, W x * (u j x * v j x))^2 ≤
        (∑ j, ∑ x, W x * (u j x * u j x)) * ∑ j, ∑ x, W x * (v j x * v j x) := by
    intro u v
    simp only [← Fintype.sum_prod_type']
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => ?_) (fun z _ => ?_)
      (fun z _ => le_of_eq (by ring))
    · exact mul_nonneg (h.nn _) (mul_self_nonneg _)
    · exact mul_nonneg (h.nn _) (mul_self_nonneg _)
  have mid : ∀ s, (A (s+1))^2 ≤ A s * A (s+2) := by
    intro s
    refine le_trans (le_of_eq ?_) (cs (fun j => (op K)^[s] (g j)) (fun j => (op K)^[s+2] (g j)))
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have := h.adj ((op K)^[s] (g j)) ((op K)^[s+1] (g j))
    rw [← Function.iterate_succ_apply' (op K) s, ← Function.iterate_succ_apply' (op K) (s+1)]
      at this
    exact this.symm
  have step : ∀ s, r^2 * A s ≤ A (s+1) := by
    intro s
    induction s with
    | zero =>
      have hc := cs g (fun j => op K (g j))
      have hh : (r * A 0)^2 ≤ A 0 * A 1 :=
        le_trans (pow_le_pow_left₀ (mul_nonneg hr (hA0 0)) h1 2) hc
      rcases (hA0 0).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact hA0 1
      · refine le_of_mul_le_mul_left ?_ h0
        calc A 0 * (r^2 * A 0) = (r * A 0)^2 := by ring
          _ ≤ _ := hh
    | succ s ih =>
      rcases (hA0 s).eq_or_lt with h0 | h0
      · have : (A (s+1))^2 ≤ 0 := (mid s).trans_eq (by rw [← h0, zero_mul])
        have h' : A (s+1) = 0 := by nlinarith [sq_nonneg (A (s+1))]
        rw [h', mul_zero]; exact hA0 _
      · refine le_of_mul_le_mul_left ?_ h0
        calc A s * (r^2 * A (s+1)) = (r^2 * A s) * A (s+1) := by ring
          _ ≤ A (s+1) * A (s+1) := mul_le_mul_of_nonneg_right ih (hA0 _)
          _ = (A (s+1))^2 := by ring
          _ ≤ _ := mid s
  rw [hev]
  induction s with
  | zero => simp only [mul_zero, pow_zero, one_mul]; exact le_rfl
  | succ s ih =>
    calc r^(2*(s+1)) * ∑ j, ∑ x, W x * (g j x * g j x)
        = r^2 * (r^(2*s) * ∑ j, ∑ x, W x * (g j x * g j x)) := by ring
      _ ≤ r^2 * A s := mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      _ ≤ A (s+1) := step s

end Chain

/-- Two laws at total variation at most 1/2 cannot be separated by a signal
larger than twice the noise. -/
theorem two_laws {X : Type} [Fintype X] (p p' f : X → ℝ) (h0 : ∀ x, 0 ≤ p x)
    (h0' : ∀ x, 0 ≤ p' x) (h1 : ∑ x, p x = 1) (h1' : ∑ x, p' x = 1)
    (hd : ∑ x, |p x - p' x| ≤ 1) {v : ℝ}
    (hv : ∑ x, p x * (f x - ∑ y, p y * f y)^2 ≤ v)
    (hv' : ∑ x, p' x * (f x - ∑ y, p' y * f y)^2 ≤ v) :
    (∑ x, p x * f x - ∑ x, p' x * f x)^2 ≤ 4 * v := by
  set m := ∑ y, p y * f y with hm
  set m' := ∑ y, p' y * f y with hm'
  let c := (m + m')/2
  have e1 : m - m' = ∑ x, (p x - p' x) * (f x - c) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, h1, h1']
    rw [← hm, ← hm']; ring
  have e2 : ∀ (r : X → ℝ) (μ : ℝ), ∑ x, r x = 1 → ∑ x, r x * f x = μ →
      ∑ x, r x * (f x - c)^2 = ∑ x, r x * (f x - μ)^2 + (μ - c)^2 := by
    intro r μ hr hμ
    have : ∀ x, r x * (f x - c)^2 =
        r x * (f x - μ)^2 + (2*(μ-c)) * (r x * f x) - (2*(μ-c)*μ) * r x + (μ-c)^2 * r x :=
      fun x => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hμ]
    ring
  have cs : (m - m')^2 ≤ (∑ x, |p x - p' x|) * ∑ x, |p x - p' x| * (f x - c)^2 := by
    rw [e1]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => abs_nonneg _)
      (fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun x _ => ?_)
    rw [mul_pow, ← sq_abs (p x - p' x)]; exact le_of_eq (by ring)
  have hb : ∑ x, |p x - p' x| * (f x - c)^2 ≤
      ∑ x, p x * (f x - c)^2 + ∑ x, p' x * (f x - c)^2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_le]; constructor <;> linarith [h0 x, h0' x]
  have hb0 : 0 ≤ ∑ x, |p x - p' x| * (f x - c)^2 :=
    sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  rw [e2 p m h1 hm.symm, e2 p' m' h1' hm'.symm] at hb
  have hc : (m - c)^2 + (m' - c)^2 = (m-m')^2/2 := by simp only [c]; ring
  have := cs.trans (mul_le_of_le_one_left hb0 hd)
  linarith

end Forest.Low
