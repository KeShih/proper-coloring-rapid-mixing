import Endpoint.ThinningMomentStep
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Bounded differences for finite Bernoulli masks -/

open Finset

noncomputable section
namespace Endpoint.Thinning.Moments

variable {V : Type*} [DecidableEq V] {s : Finset V} {i : V} {r L : ℝ} {f : Finset V → ℝ}

/-- The function changes by at most L on every edge of the mask cube. -/
def Lip (s : Finset V) (f : Finset V → ℝ) (L : ℝ) : Prop :=
  ∀ R ⊆ s, ∀ i ∈ s, i ∉ R → |f (insert i R) - f R| ≤ L

def blend (r : ℝ) (i : V) (f : Finset V → ℝ) (R : Finset V) :=
  (1-r) * f R + r * f (insert i R)

theorem avg_insert (hi : i ∉ s) (r : ℝ) (f : Finset V → ℝ) :
    avg (insert i s) r f = avg s r (blend r i f) := by
  rw [avg, sum_powerset_insert hi, ← sum_add_distrib, avg]
  refine sum_congr rfl fun R hR => ?_
  have hr := notMem_mono (mem_powerset.mp hR) hi
  have h₁ : insert i s \ R = insert i (s \ R) := by
    ext j
    by_cases h : j = i <;> simp [h,hr]
  have h₂ : insert i s \ insert i R = s \ R := by
    ext j
    by_cases h : j = i <;> simp [h,hi]
  rw [prob, prob, prob, h₁, h₂, card_insert_of_notMem hr,
    card_insert_of_notMem (show i ∉ s \ R from notMem_mono sdiff_subset hi), blend]
  ring

lemma avg_mono (hr : 0 ≤ r) (hr' : r ≤ 1) {g : Finset V → ℝ}
    (h : ∀ R ⊆ s, f R ≤ g R) : avg s r f ≤ avg s r g :=
  sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (h R (mem_powerset.mp hR))
    (prob_nonneg s r hr hr' R)

theorem Lip.blend (hr : 0 ≤ r) (hr' : r ≤ 1) (hl : Lip (insert i s) f L) :
    Lip s (blend r i f) L := by
  intro R hR j hj hnj
  by_cases hi : i = j
  · subst i
    have h := hl R (hR.trans (subset_insert _ _)) j (mem_insert_self _ _) hnj
    rw [Moments.blend,Moments.blend,insert_idem,
      show (1-r)*f (insert j R)+r*f (insert j R) - ((1-r)*f R + r*f (insert j R)) =
        (1-r)*(f (insert j R)-f R) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h
  have ha := hl R (hR.trans (subset_insert _ _)) j (mem_insert_of_mem hj) hnj
  have hb := hl (insert i R) (insert_subset_insert i hR) j (mem_insert_of_mem hj)
    (by simp [Ne.symm hi,hnj])
  rw [Moments.blend,Moments.blend,insert_comm,
    show (1-r)*f (insert j R)+r*f (insert j (insert i R)) -
      ((1-r)*f R + r*f (insert i R)) =
      (1-r)*(f (insert j R)-f R)+r*(f (insert j (insert i R))-f (insert i R)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 := sub_nonneg.mpr hr'
  rw [abs_mul, abs_mul,abs_of_nonneg h1,abs_of_nonneg hr]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha h1)
    (mul_le_mul_of_nonneg_left hb hr)).trans_eq (by ring)

def moment (s : Finset V) (r : ℝ) (f : Finset V → ℝ) (k : ℕ) :=
  avg s r (fun R => (f R - avg s r f)^(2*k))

theorem step (hi : i ∉ s) (hr : 0 ≤ r) (hr' : r ≤ 1) (hl : Lip (insert i s) f L)
    (n : ℕ) :
    moment (insert i s) r f (n+1) ≤ moment s r (blend r i f) (n+1) +
      coeff (2*n) * L^2 * (L^(2*n) + moment s r (blend r i f) n) := by
  let m := avg s r (blend r i f)
  unfold moment
  rw [avg_insert hi, avg_insert hi, show 2*(n+1) = 2*n+2 by omega]
  have hlin {g k : Finset V → ℝ} (a b : ℝ) :
      avg s r (fun R => g R + a*(b+k R)) = avg s r g + a*(b + avg s r k) := by
    conv_rhs => rhs; rhs; lhs; rw [← avg_const s r b]
    simp only [avg, mul_add, sum_add_distrib, mul_left_comm a, mul_sum]
  rw [← hlin]
  refine avg_mono hr hr' ?_
  intro R hR
  have hd := hl R (hR.trans (subset_insert _ _)) i (mem_insert_self _ _) (notMem_mono hR hi)
  have h := bernoulli n hr hr' (x := f R - m) (y := f (insert i R) - m)
    (by simpa only [sub_sub_sub_cancel_right] using hd)
  dsimp only at h
  rw [show (1-r)*(f R-m)+r*(f (insert i R)-m) = blend r i f R-m by unfold blend; ring] at h
  exact h

def factor (L : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff (2*k) * L^2 * (L^(2*k) + factor L k)

lemma factor_nonneg (hL : 0 ≤ L) (k : ℕ) : 0 ≤ factor L k := by
  induction k with
  | zero => simp [factor]
  | succ k ih =>
    have := coeff_nonneg (2*k)
    rw [factor]
    positivity

theorem bounded (hr : 0 ≤ r) (hr' : r ≤ 1) (hL : 0 ≤ L) (hl : Lip s f L)
    {M : ℝ} (hM : 1 ≤ M) (hs : s.card ≤ M) (n : ℕ) :
    moment s r f n ≤ factor L n * M^n := by
  have hm : 0 ≤ M := by linarith
  induction n generalizing s f with
  | zero => simp [moment,avg_const,factor]
  | succ n ih =>
    suffices H : moment s r f (n+1) ≤ s.card * (factor L (n+1) * M^n) by
      rw [pow_succ,← mul_assoc,mul_comm _ M]
      exact H.trans (mul_le_mul_of_nonneg_right hs
        (mul_nonneg (factor_nonneg hL _) (by positivity)))
    induction s using Finset.induction_on generalizing f with
    | empty => simp [moment,avg,prob]
    | @insert i s hi hstep =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs ⊢
      have hs' : (s.card : ℝ) ≤ M := by linarith
      have hib := Lip.blend hr hr' hl
      have h₁ := hstep hib hs'
      have h₂ := ih hib hs'
      refine (step hi hr hr' hl n).trans ?_
      rw [add_mul,one_mul]
      refine add_le_add h₁ ?_
      rw [factor, mul_assoc (coeff _ * L^2),add_mul]
      have := coeff_nonneg (2*n)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)) h₂)
        (by positivity)

lemma avg_card (s : Finset V) (r : ℝ) :
    avg s r (fun R => (R.card : ℝ)) = r * s.card := by
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | @insert i s hi ih =>
    rw [avg_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have h : avg s r (blend r i fun R => (R.card : ℝ)) =
        avg s r (fun R => (R.card : ℝ)) + avg s r (fun _ => r) := by
      unfold avg
      rw [← sum_add_distrib]
      refine sum_congr rfl fun R hR => ?_
      rw [blend,card_insert_of_notMem (notMem_mono (mem_powerset.mp hR) hi)]
      push_cast
      ring
    rw [h, ih, avg_const]
    ring

lemma card_lip (s : Finset V) : Lip s (fun R => (R.card : ℝ)) 1 := by
  intro R _ i _ hi
  simp [card_insert_of_notMem hi]

end Endpoint.Thinning.Moments
