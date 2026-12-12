import Endpoint.Masks

/-! # Exceptional assignments in the comparison of report means -/

namespace Endpoint.Masks.Parent
open Finset
noncomputable section

variable {X Y S W : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype W]
  (P : Parent X Y)

/-- Joint residual law used to charge all exceptional second moments
to the original, uncentred test. -/
structure Lift (S : Type*) [Fintype S] where
  kernel : X → S → ℝ
  nonneg : ∀ x a, 0 ≤ kernel x a
  normalized : ∀ x, ∑ a, kernel x a = 1
  f : S → ℝ
  bad : S → Bool
  expectation : ∀ x, P.F x = avg (kernel x) f
  irregular : ∀ x, ¬ P.regular x → ∀ a, kernel x a ≠ 0 → bad a

variable {P} (L : P.Lift S)

def Lift.badCost (x : X) :=
  avg (L.kernel x) (fun a => if L.bad a then L.f a ^ 2 else 0)

lemma Lift.badCost_nonneg (x : X) : 0 ≤ L.badCost x := by
  apply sum_nonneg
  intro a _
  apply mul_nonneg (L.nonneg x a)
  dsimp only
  split <;> positivity

lemma Lift.jensen (x : X) (h : ∀ a, L.kernel x a ≠ 0 → L.bad a) :
    P.F x ^ 2 ≤ L.badCost x := by
  rw [L.expectation]
  refine (avg_sq (L.nonneg x) L.f).trans_eq ?_
  rw [L.normalized, one_mul]
  apply sum_congr rfl
  intro a _
  by_cases ha : L.kernel x a = 0
  · simp [ha]
  · simp [h a ha]

/-- Exceptional cutoff for each report, supported where all lifts are bad. -/
structure Cutoff where
  π : X → Y → ℝ
  lower : ∀ x y, 0 ≤ π x y
  upper : ∀ x y, π x y ≤ 1
  support : ∀ x y, 0 < P.t x y → 0 < π x y → ∀ a, L.kernel x a ≠ 0 → L.bad a

variable {L} (b : Cutoff L)

def Cutoff.U := avg P.μ fun x => avg (P.p x) fun y => P.t x y * b.π x y * P.e y ^ 2

def Cutoff.covariance := avg P.μ fun x => avg (P.p x) fun y =>
  (P.F x - P.e y) * (P.t x y * P.e y * b.π x y)

lemma Cutoff.U_nonneg : 0 ≤ b.U :=
  sum_nonneg fun x _ => mul_nonneg (P.μ_nonneg x) (sum_nonneg fun y _ =>
    mul_nonneg (P.p_nonneg x y)
      (mul_nonneg (mul_nonneg (P.t_nonneg x y) (b.lower x y)) (sq_nonneg _)))

private lemma row_sum {p f g : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (a d : ℝ) (h : ∀ y, a * f y + g y ≤ d) :
    a * avg p f + avg p g ≤ d := by
  unfold avg
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ y, p y * d := sum_le_sum fun y _ => by
      rw [mul_left_comm a, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h y) (hp y)
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- The exceptional covariance and mean loss together are controlled by
one original bad-event second moment. -/
theorem Cutoff.compare : 2 * b.covariance + b.U ≤ avg P.μ L.badCost := by
  unfold Cutoff.covariance Cutoff.U
  change 2 * (∑ x, P.μ x * _) + (∑ x, P.μ x * _) ≤ ∑ x, P.μ x * L.badCost x
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm 2, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg x)
  apply row_sum (P.p_nonneg x) (P.p_sum x)
  intro y
  have ha := P.t_nonneg x y
  have hb := b.lower x y
  have h : P.t x y * b.π x y * P.F x ^ 2 ≤ L.badCost x := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul]; exact L.badCost_nonneg x
    rcases hb.eq_or_lt with k|k
    · rw [← k, mul_zero, zero_mul]; exact L.badCost_nonneg x
    exact (mul_le_of_le_one_left (sq_nonneg _)
      (mul_le_one₀ (P.t_le x y) hb (b.upper x y))).trans (L.jensen x (b.support x y h k))
  linear_combination h + mul_nonneg (mul_nonneg ha hb) (sq_nonneg (P.F x - P.e y))

/-- A scalar-centering estimate needs no second exceptional estimate
for the centered posterior. -/
def scalarCost (P : Parent X Y) := avg P.μ fun x =>
  avg (P.p x) (fun y => P.t x y * (P.e y - P.d) ^ 2) +
  if P.regular x then 0 else P.d ^ 2

lemma Lift.error_le (L : Lift P S) : P.error ≤ P.scalarCost + avg P.μ L.badCost := by
  unfold error scalarCost avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg x)
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.p_sum, one_mul]
  unfold exceptional
  by_cases hx : P.regular x
  · simp [hx, L.badCost_nonneg x]
  · simp [hx]
    linarith [L.jensen x (L.irregular x hx)]

private lemma absorb_single {U S B D : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hc : 2 * S + U ≤ B) (hs : S ^ 2 ≤ D * U) :
    U ≤ 2 * B + 4 * D := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]; positivity
  apply (mul_le_mul_iff_of_pos_right h).mp
  linear_combination 2 * mul_le_mul_of_nonneg_right hc h.le + 4 * hs +
    sq_nonneg (U + 2 * S)

/-- The covariance bounds are used after averaging. Individual histories
can have either sign for their exceptional-score covariance. -/
theorem exceptional_bound (ν : W → ℝ) (parents : W → Parent X Y)
    (lifts : ∀ w, (parents w).Lift S) (cutoffs : ∀ w, Cutoff (lifts w))
    (hν : ∀ w, 0 ≤ ν w) (J : W → ℝ) (hJ : ∀ w, 0 ≤ J w)
    {K B D : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hbad : avg ν (fun w => avg (parents w).μ (lifts w).badCost) ≤ B)
    (hscalar : ∀ w, (parents w).scalarCost ≤ K * (J w + (cutoffs w).U))
    (hpair : (avg ν J / 2) ^ 2 ≤ D * avg ν J)
    (hcov : avg ν (fun w => (cutoffs w).covariance) ^ 2 ≤
      D * avg ν (fun w => (cutoffs w).U)) :
    avg ν (fun w => (parents w).error) ≤ K * (2 * B + 8 * D) + B := by
  have hu := absorb_single (sum_nonneg fun w _ =>
    mul_nonneg (hν w) (cutoffs w).U_nonneg) hd hb (S := avg ν (fun w =>
      (cutoffs w).covariance)) (by
        refine le_trans ?_ hbad
        unfold avg
        rw [mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro w _
        rw [mul_left_comm 2, ← mul_add]
        exact mul_le_mul_of_nonneg_left (cutoffs w).compare (hν w)) hcov
  change avg ν (fun w => (cutoffs w).U) ≤ 2 * B + 4 * D at hu
  have hj : avg ν J ≤ 4 * D := by
    have hn : 0 ≤ avg ν J := sum_nonneg fun w _ => mul_nonneg (hν w) (hJ w)
    rcases hn.eq_or_lt with h|h
    · rw [← h]; positivity
    apply (mul_le_mul_iff_of_pos_right h).mp
    linear_combination 4 * hpair
  calc
    _ ≤ K * (avg ν J + avg ν (fun w => (cutoffs w).U)) +
          avg ν (fun w => avg (parents w).μ (lifts w).badCost) := by
      unfold avg
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro w _
      rw [← mul_add, mul_left_comm K, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((lifts w).error_le.trans
        (add_le_add_left (hscalar w) _)) (hν w)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hu, hj]) hk) hbad

end
end Endpoint.Masks.Parent
