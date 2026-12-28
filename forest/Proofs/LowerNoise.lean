import Proofs.LowerChain
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The noise of Hamming-Lipschitz statistics under a local chain, the signal
of the number of remembered sites, and the resulting lower bound. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Low

variable {n q : ℕ}

def hd (x y : Coloring n q) : ℝ := ((univ.filter fun i => x i ≠ y i).card : ℝ)

theorem hd_nn (x y : Coloring n q) : 0 ≤ hd x y := Nat.cast_nonneg _

theorem hd_sum (x y : Coloring n q) : hd x y = ∑ i, if x i ≠ y i then (1:ℝ) else 0 := by
  unfold hd; rw [sum_boole]

theorem hd_comm (x y : Coloring n q) : hd x y = hd y x := by
  unfold hd; congr 2; ext i; simp [ne_comm]

theorem hd_tri (x y z : Coloring n q) : hd x z ≤ hd x y + hd y z := by
  simp only [hd_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h1 : x i = y i <;> by_cases h2 : y i = z i <;> by_cases h3 : x i = z i <;>
    simp_all

theorem hd_self (x : Coloring n q) : hd x x = 0 := by simp [hd]

theorem hd_le (x y : Coloring n q) : hd x y ≤ n := by
  unfold hd
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Lipschitz on the support, for the Hamming distance. -/
def LipOn (W : Weight n q) (f : Weight n q) (l : ℝ) : Prop :=
  ∀ x y, 0 < W x → 0 < W y → |f x - f y| ≤ l * hd x y

structure Model (W : Weight n q) (K : Transition n q) (L : ℝ) : Prop extends Chain W K where
  move : ∀ x y, 0 < W x → K x y ≠ 0 → hd x y ≤ 2
  marg : ∀ (i : Fin n) (a : Fin q), ∑ x, (if x i = a then W x else 0) = mass W / q
  lip : ∀ f l, 0 ≤ l → LipOn W f l → LipOn W (op K f) ((1 + L/n) * l)

namespace Model
variable {W : Weight n q} {K : Transition n q} {L : ℝ} (h : Model W K L)
include h

theorem one_step {f : Weight n q} {l : ℝ} (hl : 0 ≤ l) (hf : LipOn W f l)
    {z : Coloring n q} (hz : 0 < W z) (m : ℝ) :
    ∑ y, K z y * (f y - m)^2 ≤ 4*l^2 + (op K f z - m)^2 := by
  have hr := h.row z hz
  have split : ∀ c : ℝ, ∑ y, K z y * (f y - c)^2 =
      ∑ y, K z y * (f y - op K f z)^2 + (op K f z - c)^2 := by
    intro c
    set μ := op K f z with hμ
    have hμ' : ∑ y, K z y * f y = μ := rfl
    have : ∀ y, K z y * (f y - c)^2 =
        K z y * (f y - μ)^2 + (2*(μ-c)) * (K z y * f y) - (2*(μ-c)*μ) * K z y
          + (μ-c)^2 * K z y := fun y => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hμ']
    ring
  have h1 : ∑ y, K z y * (f y - f z)^2 ≤ 4*l^2 := by
    calc ∑ y, K z y * (f y - f z)^2 ≤ ∑ y, K z y * (4*l^2) := by
          refine sum_le_sum fun y _ => ?_
          by_cases hk : K z y = 0
          · rw [hk, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (h.knn z y)
            have h2 := hf y z (h.keep hz hk) hz
            have h3 : |f y - f z| ≤ l * 2 := h2.trans
              (mul_le_mul_of_nonneg_left ((hd_comm y z).trans_le (h.move z y hz hk)) hl)
            calc (f y - f z)^2 = |f y - f z|^2 := (sq_abs _).symm
              _ ≤ (l*2)^2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
              _ = 4*l^2 := by ring
      _ = 4*l^2 := by rw [← sum_mul, hr, one_mul]
  have h2 := split (f z)
  have h3 := split m
  nlinarith [sq_nonneg (op K f z - f z)]

/-- Variance after t steps from any supported start. -/
theorem noise (hL : 0 ≤ L) (t : ℕ) {x : Coloring n q} (hx : 0 < W x) :
    ∀ {f : Weight n q} {l : ℝ}, 0 ≤ l → LipOn W f l →
      ∑ y, steps K t x y * (f y - op (steps K t) f x)^2 ≤ 4*t*(1+L/n)^(2*t)*l^2 := by
  have hρ : 1 ≤ 1 + L/n := by
    have : 0 ≤ L/n := div_nonneg hL (Nat.cast_nonneg n)
    linarith
  induction t with
  | zero =>
    intro f l _ _
    rw [op_steps_zero]
    simp [steps]
  | succ t ih =>
    intro f l hl hf
    rw [op_steps_succ]
    set m := op (steps K t) (op K f) x with hm
    have hρ0 : 0 ≤ 1 + L/n := zero_le_one.trans hρ
    calc ∑ y, steps K (t+1) x y * (f y - m)^2
        = ∑ z, steps K t x z * ∑ y, K z y * (f y - m)^2 := by
          simp only [steps, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
      _ ≤ ∑ z, steps K t x z * (4*l^2 + (op K f z - m)^2) := by
          refine sum_le_sum fun z _ => ?_
          by_cases hz : steps K t x z = 0
          · rw [hz, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (h.one_step hl hf (h.steps_keep hx hz) m)
              (h.steps_nn t x z)
      _ = 4*l^2 + ∑ z, steps K t x z * (op K f z - m)^2 := by
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul, h.steps_row t hx, one_mul]
      _ ≤ 4*l^2 + 4*t*(1+L/n)^(2*t)*((1+L/n)*l)^2 :=
          add_le_add le_rfl (ih (mul_nonneg hρ0 hl) (h.lip f l hl hf))
      _ ≤ 4*(1+L/n)^(2*(t+1))*l^2 + 4*t*(1+L/n)^(2*t)*((1+L/n)*l)^2 := by
          have h1 := one_le_pow₀ (n := 2*(t+1)) hρ
          nlinarith [sq_nonneg l]
      _ = 4*((t+1:ℕ):ℝ)*(1+L/n)^(2*(t+1))*l^2 := by push_cast; ring

end Model

/-- Centered indicators of the events y i = a. -/
def ind (j : Fin n × Fin q) : Weight n q := fun y => (if y j.1 = j.2 then 1 else 0) - 1/q

theorem ind_gram (hq : 0 < q) (x y : Coloring n q) :
    ∑ j, ind j x * ind j y = n*(1-1/q) - hd x y := by
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Fintype.sum_prod_type, hd_sum]
  have : ∀ i : Fin n, ∑ a : Fin q, ind (i,a) x * ind (i,a) y =
      (1-1/q) - if x i ≠ y i then (1:ℝ) else 0 := by
    intro i
    simp only [ind, sub_mul, mul_sub, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hxy : x i = y i
    · simp only [hxy, ne_eq, not_true, if_false, if_true]; field_simp; ring
    · simp only [hxy, ne_eq, not_false_iff, if_true, if_false]; field_simp; ring
  simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem exp_le_one_sub {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1/2) : Real.exp (-(2*u)) ≤ 1 - u := by
  have h2 := Real.add_one_le_exp (2*u)
  have h3 : Real.exp (-(2*u)) * Real.exp (2*u) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(2*u))
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

namespace Model
variable {W : Weight n q} {K : Transition n q} {L : ℝ} (h : Model W K L)
include h

/-- Mean Hamming distance to any fixed coloring under the stationary law. -/
theorem mean_hd (x : Coloring n q) :
    ∑ y, prob W y * hd x y = n*(1-1/q) := by
  have hp : ∀ i : Fin n, ∑ y, prob W y * (if x i ≠ y i then (1:ℝ) else 0) = 1 - 1/q := by
    intro i
    have h1 : ∑ y, prob W y * (if y i = x i then (1:ℝ) else 0) = 1/q := by
      simp only [mul_ite, mul_one, mul_zero, prob]
      have := h.marg i (x i)
      rw [show (∑ y, if y i = x i then W y / mass W else 0) =
        (∑ y, if y i = x i then W y else 0) / mass W by
          rw [sum_div]; exact sum_congr rfl fun y _ => by split_ifs <;> simp, this,
        div_right_comm, div_self h.pos.ne']
    have h2 : ∀ y : Coloring n q, prob W y * (if x i ≠ y i then (1:ℝ) else 0) =
        prob W y - prob W y * (if y i = x i then (1:ℝ) else 0) := by
      intro y
      by_cases hy : x i = y i
      · simp [hy]
      · simp [hy, Ne.symm hy]
    simp only [h2, sum_sub_distrib, h1, h.prob_sum]
  simp only [hd_sum, mul_sum]
  rw [sum_comm]
  simp only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Average number of remembered sites after an even number of steps. -/
theorem signal (hq : 2 ≤ q) (hn : 8 ≤ n) (s : ℕ) :
    ∑ x, prob W x * op (steps K (2*s)) (hd x) x ≤
      n*(1-1/q) - n/2 * Real.exp (-(16*s/n)) := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0:ℝ) < n := by linarith
  have hq1 : (1:ℝ)/q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hq'
  have hq2 : (0:ℝ) < 1/q := by positivity
  set V : ℝ := n*(1-1/q) with hV
  have hVn : (n:ℝ)/2 ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 < V := by linarith
  let Φ : ℕ → ℝ := fun t => ∑ j : Fin n × Fin q, ∑ x, W x * (ind j x * op (steps K t) (ind j) x)
  have hΦ : ∀ t, Φ t = ∑ x, W x * (V - op (steps K t) (hd x) x) := by
    intro t
    simp only [Φ]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    rcases (h.nn x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · congr 1
      simp only [op, mul_sum]
      rw [sum_comm]
      have : ∀ y, ∑ j : Fin n × Fin q, ind j x * (steps K t x y * ind j y) =
          steps K t x y * (V - hd x y) := by
        intro y
        rw [← ind_gram (by omega) x y, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp only [this, mul_sub, sum_sub_distrib, ← sum_mul, h.steps_row t hx, one_mul]
  have h0 : ∑ j : Fin n × Fin q, ∑ x, W x * (ind j x * ind j x) = mass W * V := by
    have := hΦ 0
    simp only [Φ, op_steps_zero, hd_self, sub_zero] at this
    rw [this, ← sum_mul, mass]
  have h1 : (1-2/V) * ∑ j : Fin n × Fin q, ∑ x, W x * (ind j x * ind j x) ≤
      ∑ j : Fin n × Fin q, ∑ x, W x * (ind j x * op K (ind j) x) := by
    have hk : ∀ f : Weight n q, op (steps K 1) f = op K f := fun f => by
      rw [show (1:ℕ) = 0+1 from rfl, op_steps_succ, op_steps_zero]
    have := hΦ 1
    simp only [Φ, hk] at this
    rw [this, h0, show (1-2/V) * (mass W * V) = mass W * (V-2) by field_simp, mass, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rcases (h.nn x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hx.le
      have : op K (hd x) x ≤ 2 := by
        calc op K (hd x) x ≤ ∑ y, K x y * 2 := by
              refine sum_le_sum fun y _ => ?_
              by_cases hy : K x y = 0
              · rw [hy, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (h.move x y hx hy) (h.knn x y)
          _ = 2 := by rw [← sum_mul, h.row x hx, one_mul]
      linarith
  have h4 : 2/V ≤ 4/n := by
    rw [div_le_div_iff₀ hV0 hn0]; linarith
  have h5 : (4:ℝ)/n ≤ 1/2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have h6 : Real.exp (-(2*(4/n))) ≤ 1 - 2/V :=
    (exp_le_one_sub (by positivity) h5).trans (by linarith)
  have hr : 0 ≤ 1 - 2/V := (Real.exp_pos _).le.trans h6
  have h7 := h.even_growth (ind (n := n) (q := q)) hr h1 s
  have h8 : Real.exp (-(16*s/n)) ≤ (1-2/V)^(2*s) := by
    calc Real.exp (-(16*s/n)) = (Real.exp (-(2*(4/n))))^(2*s) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h6 _
  have h9 : ∑ x, prob W x * op (steps K (2*s)) (hd x) x = V - Φ (2*s) / mass W := by
    rw [hΦ]
    have : ∀ x, prob W x * op (steps K (2*s)) (hd x) x =
        V * prob W x - W x * (V - op (steps K (2*s)) (hd x) x) / mass W := by
      intro x; unfold prob; ring
    simp only [this, sum_sub_distrib, ← mul_sum, h.prob_sum, mul_one, sum_div]
  rw [h9]
  have h10 : n/2 * Real.exp (-(16*s/n)) ≤ Φ (2*s) / mass W := by
    rw [le_div_iff₀ h.pos]
    refine le_trans ?_ h7
    rw [h0]
    calc n/2 * Real.exp (-(16*s/n)) * mass W ≤ V * (1-2/V)^(2*s) * mass W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hVn h8 (Real.exp_pos _).le hV0.le) h.pos.le
      _ = _ := by ring
  linarith

theorem near_dist {δ : ℝ} {t : ℕ} (ht : near W K δ t) (x : Coloring n q)
    (hx : 0 < W x) : n*(1-1/q) - n*δ ≤ op (steps K t) (hd x) x := by
  have h1 := ht x hx
  have h2 := h.mean_hd x
  have h3 : op (steps K t) (hd x) x - n*(1-1/q) =
      ∑ y, (steps K t x y - prob W y) * (hd x y - n/2) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, h2, h.steps_row t hx, h.prob_sum]
    simp only [op]; ring
  have h4 : |∑ y, (steps K t x y - prob W y) * (hd x y - n/2)| ≤
      (∑ y, |steps K t x y - prob W y|) * (n/2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hd_nn x y, hd_le x y]
  have h5 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h6 := (abs_le.mp h4).1
  nlinarith

/-- A supported state remembers more than average. -/
theorem exists_start (hq : 2 ≤ q) (hn : 8 ≤ n) (s : ℕ) :
    ∃ x, 0 < W x ∧ op (steps K (2*s)) (hd x) x ≤
      n*(1-1/q) - n/2 * Real.exp (-(16*s/n)) := by
  by_contra hc
  push Not at hc
  have h1 := h.signal hq hn s
  set B := n*(1-1/q) - n/2 * Real.exp (-(16*s/n)) with hB
  have h2 : ∑ x, prob W x * B < ∑ x, prob W x * op (steps K (2*s)) (hd x) x := by
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h.pos.ne'
    have hx' : 0 < W x := lt_of_le_of_ne (h.nn x) (Ne.symm hx)
    refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ x, ?_⟩
    · rcases (h.nn y).eq_or_lt with hy | hy
      · simp [prob, ← hy]
      · exact mul_le_mul_of_nonneg_left (hc y hy).le (h.prob_nn y)
    · exact mul_lt_mul_of_pos_left (hc x hx') (div_pos hx' h.pos)
  rw [← sum_mul, h.prob_sum, one_mul] at h2
  exact absurd h1 (not_le.mpr h2)

/-- A supported state whose mean distance to x is at least the stationary one. -/
theorem exists_far (t : ℕ) (x : Coloring n q) :
    ∃ z, 0 < W z ∧ n*(1-1/q) ≤ op (steps K t) (hd x) z := by
  by_contra hc
  push Not at hc
  have h1 : ∑ z, prob W z * op (steps K t) (hd x) z = n*(1-1/q) := by
    rw [← h.mean_hd x]
    have := h.invariant_steps t (hd x)
    simp only [prob, div_mul_eq_mul_div, ← sum_div, this]
  have h2 : ∑ z, prob W z * op (steps K t) (hd x) z < ∑ z, prob W z * (n*(1-1/q)) := by
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero h.pos.ne'
    have hz' : 0 < W z := lt_of_le_of_ne (h.nn z) (Ne.symm hz)
    refine sum_lt_sum (fun y _ => ?_) ⟨z, mem_univ z, ?_⟩
    · rcases (h.nn y).eq_or_lt with hy | hy
      · simp [prob, ← hy]
      · exact mul_le_mul_of_nonneg_left (hc y hy).le (h.prob_nn y)
    · exact mul_lt_mul_of_pos_left (hc z hz') (div_pos hz' h.pos)
  rw [h1, ← sum_mul, h.prob_sum, one_mul] at h2
  exact lt_irrefl _ h2

/-- The inequality forced by mixing at an even time. -/
theorem noise_beats_signal (hL : 0 ≤ L) (hq : 2 ≤ q) (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ≤ 1/4)
    {s : ℕ} (hs : near W K δ (2*s)) :
    (n:ℝ)^2 ≤ 128 * s * Real.exp ((32+4*L)*s/n) := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨x, hx, hx'⟩ := h.exists_start hq hn s
  obtain ⟨z, hz, hz'⟩ := h.exists_far (2*s) x
  have hf : LipOn W (hd x) 1 := by
    intro y w _ _
    rw [one_mul, abs_le]
    constructor
    · linarith [hd_tri x y w]
    · linarith [hd_tri x w y, hd_comm w y]
  have v1 := h.noise hL (2*s) hx zero_le_one hf
  have v2 := h.noise hL (2*s) hz zero_le_one hf
  have hd1 : ∑ y, |steps K (2*s) x y - steps K (2*s) z y| ≤ 1 := by
    have a := hs x hx
    have b := hs z hz
    calc _ ≤ ∑ y, (|steps K (2*s) x y - prob W y| + |steps K (2*s) z y - prob W y|) := by
          refine sum_le_sum fun y _ => ?_
          have := abs_sub_le (steps K (2*s) x y) (prob W y) (steps K (2*s) z y)
          rwa [abs_sub_comm (prob W y)] at this
      _ ≤ 1 := by rw [sum_add_distrib]; linarith
  have key := two_laws _ _ (hd x) (h.steps_nn (2*s) x) (h.steps_nn (2*s) z)
    (h.steps_row _ hx) (h.steps_row _ hz) hd1 v1 v2
  have e0 := Real.exp_pos (-(16*s/n))
  have hsig : n/2 * Real.exp (-(16*s/n)) ≤
      op (steps K (2*s)) (hd x) z - op (steps K (2*s)) (hd x) x := by linarith
  have hsq : (n/2 * Real.exp (-(16*s/n)))^2 ≤
      4*(4*((2*s:ℕ):ℝ)*(1+L/n)^(2*(2*s))*1^2) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) hsig 2) ?_
    rw [← neg_sq, neg_sub]
    exact key
  have hρ : (1+L/n)^(2*(2*s)) ≤ Real.exp (4*L*s/n) := by
    calc (1+L/n)^(2*(2*s)) ≤ (Real.exp (L/n))^(2*(2*s)) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          linarith [Real.add_one_le_exp (L/n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : (Real.exp (-(16*s/n)))^2 * Real.exp (32*s/n) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  have e2 : Real.exp ((32+4*L)*s/n) = Real.exp (32*s/n) * Real.exp (4*L*s/n) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  calc (n:ℝ)^2 = 4 * ((n/2 * Real.exp (-(16*s/n)))^2 * Real.exp (32*s/n)) := by
        rw [mul_pow, mul_assoc, e1]; ring
    _ ≤ 4 * ((4*(4*((2*s:ℕ):ℝ)*(1+L/n)^(2*(2*s))*1^2)) * Real.exp (32*s/n)) := by
        gcongr
    _ ≤ 4 * ((4*(4*((2*s:ℕ):ℝ)*Real.exp (4*L*s/n)*1^2)) * Real.exp (32*s/n)) := by
        gcongr
    _ = _ := by rw [e2]; push_cast; ring

end Model
end Forest.Low
