import ColoringFiveQuarters.Defs

/-!
# Finite mask reconstruction and the report loss

The mask law can be any finite joint distribution. All marginal identities are
stated in terms of raw masses. The ratios in the cost estimates are zero on
zero mass, and the support conditions are explicit.
-/

namespace Endpoint.Masks
open Finset
noncomputable section

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Weighted sum, also used with unnormalised weights. -/
def avg (p f : X → ℝ) : ℝ := ∑ x, p x * f x

lemma avg_swap (p : X → ℝ) (q : Y → ℝ) (f : X → Y → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma avg_cs {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f g : X → ℝ) :
    avg p (fun x => f x * g x) ^ 2 ≤
      avg p (fun x => f x ^ 2) * avg p (fun x => g x ^ 2) := by
  unfold avg
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  · exact fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  · intro x _
    exact le_of_eq (by ring)

lemma avg_sq {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → ℝ) :
    avg p f ^ 2 ≤ (∑ x, p x) * avg p (fun x => f x ^ 2) := by
  simpa [avg] using avg_cs hp (fun _ => 1) f

omit [Fintype Y] in
/-- Symmetry of the two-mask law induces a symmetric kernel on reports.
The common factor 1/(Aq) can be included in the weights μ. -/
lemma pair_kernel_symm (μ : W → W → ℝ) (u : W → Y → ℝ)
    (hμ : ∀ i j, μ i j = μ j i) (z w : Y) :
    (∑ i, ∑ j, μ i j * u i z * u j w) =
      ∑ i, ∑ j, μ i j * u i w * u j z := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hμ i j]; ring

/-- Equations (27) and (28). With K the joint pair kernel, the covariance
of the comparison score is half the weighted squared difference of means. -/
theorem pair_covariance (K : Y → Y → ℝ) (p e : Y → ℝ) (F : ℝ)
    (hsymm : ∀ z w, K z w = K w z)
    (hs : ∀ z w, p z = 0 → K z w = 0) :
    2 * avg p (fun z => (F - e z) * ∑ w, K z w / p z * (e w - e z)) =
      ∑ z, ∑ w, K z w * (e z - e w) ^ 2 := by
  let f (z w : Y) := p z * ((F - e z) * (K z w / p z * (e w - e z)))
  have hf (z w : Y) : f z w = (F - e z) * K z w * (e w - e z) := by
    unfold f
    by_cases hz : p z = 0
    · simp [hz, hs z w hz]
    · field_simp
  have heq : avg p (fun z => (F - e z) * ∑ w, K z w / p z * (e w - e z)) =
      ∑ z, ∑ w, f z w := by simp only [avg, f, mul_sum]
  rw [heq, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by rw [hf, hf, hsymm z w]; ring

/-- The prefix product in (36). Mask indices start at zero. -/
def remainder (B : ℕ → ℝ) (Z : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (1 - B j / Z)

lemma telescope (B : ℕ → ℝ) (Z : ℝ) (n : ℕ) :
    ∑ j ∈ range n, B j / Z * remainder B Z j = 1 - remainder B Z n := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold remainder
    rw [prod_range_succ]
    ring

def total (u : ℕ → Y → ℝ) (j : ℕ) : ℝ := ∑ y, u j y

/-- One joint mask draw in (36), with masked full score numerator H. -/
def term (m : Y → ℝ) (u : ℕ → Y → ℝ) (Z H : ℝ) (n : ℕ) (y : Y) : ℝ :=
  ∑ j ∈ range n, u j y / m y * (H / Z) * remainder (total u) Z j

lemma sum_term (m : Y → ℝ) (u : ℕ → Y → ℝ) (Z H : ℝ) (n : ℕ)
    (hs : ∀ j y, m y = 0 → u j y = 0) :
    avg m (term m u Z H n) = H * (1 - remainder (total u) Z n) := by
  rw [← telescope]
  simp only [avg, term, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change _ = H * (((∑ y, u j y) / Z) * remainder (total u) Z j)
  rw [sum_div, sum_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : m y = 0
  · simp [h, hs j y h]
  · rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h]
    ring

/-- Score K in (36) for n masks, with Q represented by the raw masses M. -/
def score (μ : W → ℝ) (m g : Y → ℝ) (M : W → Y → ℝ)
    (u : W → ℕ → Y → ℝ) (Z : W → ℝ) (n : ℕ) (y : Y) : ℝ :=
  avg μ fun w => term m (u w) (Z w) (avg (M w) g) n y

lemma thinning (μ : W → ℝ) (m g : Y → ℝ) (M : W → Y → ℝ)
    (hm : ∀ y, avg μ (fun w => M w y) = m y) :
    avg μ (fun w => avg (M w) g) = avg m g := by
  unfold avg at *
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, hm]

/-- Equation (38) before dividing by A. No independence of the masks is used. -/
theorem reconstruction (μ : W → ℝ) (m g : Y → ℝ) (M : W → Y → ℝ)
    (u : W → ℕ → Y → ℝ) (Z : W → ℝ) (n : ℕ)
    (hm : ∀ y, avg μ (fun w => M w y) = m y)
    (hs : ∀ w j y, m y = 0 → u w j y = 0) :
    avg m g - avg m (score μ m g M u Z n) =
      avg μ (fun w => avg (M w) g * remainder (total (u w)) (Z w) n) := by
  unfold score
  rw [avg_swap m μ (fun y w => term m (u w) (Z w) (avg (M w) g) n y)]
  simp_rw [fun w => sum_term m (u w) (Z w) (avg (M w) g) n (hs w)]
  rw [← thinning μ m g M hm]
  unfold avg
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by ring

/-- The Cauchy estimate in (39), parameterised by the moment of the product
so the concentration input (23) can be supplied separately. -/
theorem reconstruction_sq (μ : W → ℝ) (m g : Y → ℝ) (M : W → Y → ℝ)
    (u : W → ℕ → Y → ℝ) (Z : W → ℝ) (n : ℕ)
    (hm : ∀ y, avg μ (fun w => M w y) = m y)
    (hs : ∀ w j y, m y = 0 → u w j y = 0)
    (hμ : ∀ w, 0 ≤ μ w) (hM : ∀ w y, 0 ≤ M w y)
    {C : ℝ} (hC : ∀ w, ∑ y, M w y ≤ C) :
    (avg m g - avg m (score μ m g M u Z n)) ^ 2 ≤
      C * avg m (fun y => g y ^ 2) *
        avg μ (fun w => remainder (total (u w)) (Z w) n ^ 2) := by
  rw [reconstruction μ m g M u Z n hm hs]
  refine (avg_cs hμ (fun w => avg (M w) g)
    (fun w => remainder (total (u w)) (Z w) n)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun w _ => mul_nonneg (hμ w) (sq_nonneg _))
  rw [← thinning μ m (fun y => g y ^ 2) M hm]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((avg_sq (hM w) g).trans
    (mul_le_mul_of_nonneg_right (hC w)
      (sum_nonneg fun y _ => mul_nonneg (hM w y) (sq_nonneg _)))) (hμ w)

/-- The mask-average Cauchy estimate used twice in (37), once for values
and once for differences. The coefficients can depend on the entire draw. -/
lemma mask_cauchy (μ : W → ℝ) (a v : W → X → ℝ) (t : ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (ha : ∀ w x, 0 ≤ a w x)
    (ht : ∀ x, avg μ (fun w => a w x) = t) :
    avg μ (fun w => avg (a w) (v w)) ^ 2 ≤
      (Fintype.card X * t) * avg μ (fun w => avg (a w) (fun x => v w x ^ 2)) := by
  have hsum : ∑ w, μ w * (∑ x, a w x) = Fintype.card X * t := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [avg] at ht
    simp [ht]
  rw [← hsum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun w _ => mul_nonneg (hμ w) (sum_nonneg fun x _ => ha w x)
  · exact fun w _ => mul_nonneg (hμ w)
      (sum_nonneg fun x _ => mul_nonneg (ha w x) (sq_nonneg _))
  · intro w _
    rw [mul_pow, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (avg_sq (ha w) (v w)) (sq_nonneg _)

section Correction
variable [DecidableEq Y]

/-- The correction on a regular assignment in (40), with p b = s/A. -/
def correction (p K g : Y → ℝ) (b y : Y) : ℝ :=
  if y = b then (avg p g - avg p K) / p b else 0

lemma corrected_exact (p K g : Y → ℝ) (b : Y) (hb : p b ≠ 0) :
    avg p (fun y => K y + correction p K g b y) = avg p g := by
  change (∑ y, p y * (K y + correction p K g b y)) = _
  simp only [mul_add, sum_add_distrib, correction, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true, mul_div_cancel₀ _ hb]
  unfold avg
  ring

lemma correction_second (p K g : Y → ℝ) (b : Y) (hb : p b ≠ 0) :
    avg p (fun y => correction p K g b y ^ 2) = (avg p g - avg p K) ^ 2 / p b := by
  change (∑ y, p y * correction p K g b y ^ 2) = _
  simp only [correction, ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  field_simp

end Correction

/-- Joint finite law at one parent. The unnormalised conditional-mean
identity makes sense even on impossible reports. -/
structure Parent (X Y : Type*) [Fintype X] [Fintype Y] where
  μ : X → ℝ
  F : X → ℝ
  p : X → Y → ℝ
  e : Y → ℝ
  d : ℝ
  H : X → Y → ℝ
  t : X → Y → ℝ
  regular : X → Bool
  μ_nonneg : ∀ x, 0 ≤ μ x
  μ_sum : ∑ x, μ x = 1
  p_nonneg : ∀ x y, 0 ≤ p x y
  p_sum : ∀ x, ∑ y, p x y = 1
  conditional : ∀ y, ∑ x, μ x * p x y * (F x - e y) = 0
  t_nonneg : ∀ x y, 0 ≤ t x y
  t_le : ∀ x y, t x y ≤ 1
  support : ∀ x y, t x y = 0 → H x y = 0
  exact_on_regular : ∀ x, regular x → avg (p x) (H x) = avg (p x) (fun y => e y - avg μ F)

namespace Parent
variable (P : Parent X Y)

def g (y : Y) := P.e y - avg P.μ P.F

def loss := avg P.μ fun x => avg (P.p x) fun y => P.g y ^ 2

def covariance := avg P.μ fun x => avg (P.p x) fun y => (P.F x - P.e y) * P.H x y

def cost := avg P.μ fun x => avg (P.p x) fun y => P.H x y ^ 2 / P.t x y

def exceptional (x : X) := if P.regular x then 0 else P.F x ^ 2 + P.d ^ 2

def error := avg P.μ fun x => avg (P.p x) fun y =>
    P.t x y * (P.e y - P.d) ^ 2 + P.exceptional x

lemma loss_nonneg : 0 ≤ P.loss := by
  exact sum_nonneg fun x _ => mul_nonneg (P.μ_nonneg x)
    (sum_nonneg fun y _ => mul_nonneg (P.p_nonneg x y) (sq_nonneg _))

lemma orthogonal (v : Y → ℝ) :
    avg P.μ (fun x => avg (P.p x) (fun y => (P.F x - P.e y) * v y)) = 0 := by
  simp only [avg, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun y _ => by rw [← sum_mul, P.conditional, zero_mul]

lemma centered : avg P.μ (fun x => avg (P.p x) P.g) = 0 := by
  have h : ∀ x, avg (P.p x) P.g =
      (P.F x - avg P.μ P.F) - avg (P.p x) (fun y => (P.F x - P.e y) * 1) := by
    intro x
    rw [eq_sub_iff_add_eq]
    unfold g avg
    rw [← sum_add_distrib]
    calc
      _ = ∑ y, P.p x y * (P.F x - ∑ i, P.μ i * P.F i) :=
        sum_congr rfl fun y _ => by ring
      _ = _ := by rw [← sum_mul, P.p_sum, one_mul]
  simp_rw [h]
  change (∑ x, P.μ x * (_ - _)) = 0
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  have ho := P.orthogonal (fun _ => 1)
  unfold avg at ho ⊢
  rw [P.μ_sum, one_mul, ho, sub_self, sub_zero]

/-- The identity following (41), for any choice of the common scalar d. -/
lemma projection :
    avg P.μ (fun x => (P.F x - P.d) * avg (P.p x) P.g) = P.loss := by
  have h : ∀ x, (P.F x - P.d) * avg (P.p x) P.g =
      avg (P.p x) (fun y => (P.F x - P.e y) * P.g y) +
      avg (P.p x) (fun y => P.g y ^ 2) +
      (avg P.μ P.F - P.d) * avg (P.p x) P.g := by
    intro x
    unfold avg
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by unfold g avg; ring
  simp_rw [h]
  change (∑ x, P.μ x * (_ + _ + _)) = _
  simp only [mul_add, sum_add_distrib, mul_left_comm (P.μ _) (avg P.μ P.F - P.d),
    ← mul_sum]
  have ho := P.orthogonal P.g
  have hc := P.centered
  unfold avg at ho hc ⊢
  rw [ho, hc, mul_zero, zero_add, add_zero]
  rfl

/-- Equation (41) with the child expectations written under their joint law. -/
lemma covariance_eq :
    P.covariance =
    avg P.μ (fun x => (P.F x - P.d) * avg (P.p x) (P.H x)) -
    avg P.μ (fun x => avg (P.p x) (fun y => (P.e y - P.d) * P.H x y)) := by
  unfold covariance avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_sub]
  apply congrArg (P.μ x * ·)
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

private lemma score_young (r e H t : ℝ) (ht : 0 ≤ t) (hs : t = 0 → H = 0) :
    r * e * H ≤ H ^ 2 / t + r ^ 2 * (t * e ^ 2) := by
  rcases ht.eq_or_lt with h|h
  · simp [hs h.symm, ← h]
  apply (mul_le_mul_iff_of_pos_right h).mp
  rw [add_mul, div_mul_cancel₀ _ h.ne']
  linear_combination (sq_nonneg (H - r * e * t)) / 2 +
    (sq_nonneg H) / 2 + (sq_nonneg (r * e * t)) / 2

private lemma change_young (r F d g H : ℝ) :
    r * (F - d) * (g - H) ≤ g ^ 2 + H ^ 2 + r ^ 2 * (F ^ 2 + d ^ 2) := by
  linear_combination (sq_nonneg (2*g - r*(F-d))) / 4 +
    (sq_nonneg (2*H + r*(F-d))) / 4 + (sq_nonneg (r*(F+d))) / 2

private lemma transfer_one (x : X) (y : Y) (r : ℝ) :
    r * ((P.F x - P.d) * (if P.regular x then P.H x y else P.g y)) ≤
      r * ((P.F x - P.e y) * P.H x y) + P.g y ^ 2 + 2 * (P.H x y ^ 2 / P.t x y) +
      r ^ 2 * (P.t x y * (P.e y - P.d) ^ 2 + P.exceptional x) := by
  have h := score_young r (P.e y - P.d) (P.H x y) (P.t x y)
    (P.t_nonneg x y) (P.support x y)
  have hH : P.H x y ^ 2 ≤ P.H x y ^ 2 / P.t x y := by
    rcases (P.t_nonneg x y).eq_or_lt with ht|ht
    · simp [P.support x y ht.symm]
    exact (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (sq_nonneg _) (P.t_le x y))
  unfold exceptional
  split
  · linear_combination h + hH + sq_nonneg (P.H x y) + sq_nonneg (P.g y)
  · linear_combination h + hH + change_young r (P.F x) P.d (P.g y) (P.H x y)

private lemma transfer_avg {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (r : ℝ)
    (f c g k b : W → ℝ)
    (h : ∀ w, r * f w ≤ r * c w + g w + 2 * k w + r ^ 2 * b w) :
    r * avg p f ≤ r * avg p c + avg p g + 2 * avg p k + r ^ 2 * avg p b := by
  unfold avg
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  simpa only [mul_add, mul_left_comm (p w) r, mul_left_comm (p w) 2,
    mul_left_comm (p w) (r ^ 2)] using mul_le_mul_of_nonneg_left (h w) (hp w)

/-- The adjustable parameter r implements the weighted Cauchy estimates
in §8.3 before summation over histories. -/
lemma transfer (r : ℝ) :
    r * P.loss ≤ r * P.covariance + P.loss + 2 * P.cost + r ^ 2 * P.error := by
  nth_rw 1 [← P.projection]
  unfold covariance loss cost error
  apply transfer_avg P.μ_nonneg
  intro x
  have hx : (P.F x - P.d) * avg (P.p x) P.g =
      avg (P.p x) (fun y => (P.F x - P.d) * (if P.regular x then P.H x y else P.g y)) := by
    have h : avg (P.p x) P.g =
        avg (P.p x) (fun y => if P.regular x then P.H x y else P.g y) := by
      by_cases hr : P.regular x
      · simp only [hr, if_true]
        exact (P.exact_on_regular x hr).symm
      · simp [hr]
    rw [h]
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [hx]
  apply transfer_avg (P.p_nonneg x)
  exact fun y => P.transfer_one x y r

private lemma absorb {G K E S A B D : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ r : ℝ, r * G ≤ r * S + G + 2 * K + r ^ 2 * E)
    (hk : K ≤ A * G) (he : E ≤ B) (hs : S ^ 2 ≤ D * G) :
    G ≤ 4 * D + (8 + 16 * A) * B := by
  rcases hG.eq_or_lt with h0|h0
  · rw [← h0]
    positivity
  have hc : 4 * S ≤ G + 4 * D := by
    apply (mul_le_mul_iff_of_pos_right h0).mp
    linear_combination 4 * hs + sq_nonneg (G - 2 * S)
  have hr : 0 < 2 + 4 * A := by positivity
  have hl : G ≤ 2 * S + 2 * (2 + 4 * A) * B := by
    apply (mul_le_mul_iff_of_pos_left hr).mp
    linear_combination 2 * h (2 + 4 * A) + 4 * hk +
      2 * mul_le_mul_of_nonneg_left he (sq_nonneg (2 + 4 * A))
  linear_combination 2 * hl + hc

/-- Equation (42) for arbitrary weighted parent histories. Here D bounds the
square of the order-averaged covariance per unit loss from (15) and (35).
B controls the centred restricted means and exceptional second moments from
(25), (29), (30). The covariance may have either sign at each parent. -/
theorem report_loss (ν : W → ℝ) (parents : W → Parent X Y) (hν : ∀ w, 0 ≤ ν w)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : avg ν (fun w => (parents w).cost) ≤ A * avg ν (fun w => (parents w).loss))
    (he : avg ν (fun w => (parents w).error) ≤ B)
    (hs : avg ν (fun w => (parents w).covariance) ^ 2 ≤ D * avg ν (fun w => (parents w).loss)) :
    avg ν (fun w => (parents w).loss) ≤ 4 * D + (8 + 16 * A) * B := by
  refine absorb (sum_nonneg fun w _ => mul_nonneg (hν w) (parents w).loss_nonneg)
    hA hB hD ?_ hc he hs
  intro r
  exact transfer_avg hν r _ _ _ _ _ fun w => (parents w).transfer r

end Parent

end
end Endpoint.Masks
