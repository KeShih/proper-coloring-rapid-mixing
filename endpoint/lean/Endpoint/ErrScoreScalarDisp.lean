import Endpoint.Masks

/-! # Comparing independent report means by a third mask -/

open Finset
noncomputable section

namespace Endpoint.Masks.Dispersion

variable {Y W : Type*} [Fintype Y] [Fintype W]

def diffSq (e u v : Y → ℝ) : ℝ :=
  ∑ z, ∑ w, u z * v w * (e z - e w) ^ 2

lemma diffSq_nonneg (e : Y → ℝ) {u v : Y → ℝ} (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) :
    0 ≤ diffSq e u v :=
  sum_nonneg fun z _ => sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (hu z) (hv w)) (sq_nonneg _)

lemma diffSq_comm (e u v : Y → ℝ) : diffSq e u v = diffSq e v u := by
  unfold diffSq
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma diffSq_avg (e : Y → ℝ) (μ : W → ℝ) (U : W → Y → ℝ) (v : Y → ℝ) :
    diffSq e (fun z => avg μ (fun i => U i z)) v =
      avg μ (fun i => diffSq e (U i) v) := by
  unfold diffSq avg
  simp only [sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma independent (e : Y → ℝ) (μ : W → ℝ) (U : W → Y → ℝ) :
    diffSq e (fun z => avg μ (fun i => U i z)) (fun z => avg μ (fun i => U i z)) =
      avg μ (fun i => avg μ (fun j => diffSq e (U i) (U j))) := by
  rw [diffSq_avg]
  unfold avg
  refine sum_congr rfl fun i _ => congrArg (μ i * ·) ?_
  dsimp only
  rw [diffSq_comm]
  exact (diffSq_avg e μ U (U i)).trans
    (sum_congr rfl fun j _ => congrArg (μ j * ·) (diffSq_comm _ _ _))

private lemma change_base (e u v w : Y → ℝ) (hu : ∀ z, 0 ≤ u z)
    (hv : ∀ z, 0 ≤ v z) (hw : ∀ z, 0 ≤ w z) :
    (∑ z, w z) * diffSq e u v ≤
      2 * ((∑ z, v z) * diffSq e u w) + 2 * ((∑ z, u z) * diffSq e v w) := by
  have row (k : Y) : w k * diffSq e u v ≤
      2 * ((∑ z, v z) * ∑ z, u z * w k * (e z - e k)^2) +
      2 * ((∑ z, u z) * ∑ z, v z * w k * (e z - e k)^2) := by
    rw [diffSq, mul_comm (∑ z, v z), sum_mul, sum_mul, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linear_combination mul_nonneg (mul_nonneg (mul_nonneg (hu z) (hv i)) (hw k))
      (sq_nonneg (e z + e i - 2 * e k))
  have h := sum_le_sum (s := univ) (fun k _ => row k)
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at h
  unfold diffSq at h ⊢
  rw [sum_comm (f := fun k z => u z * w k * (e z - e k)^2),
      sum_comm (f := fun k z => v z * w k * (e z - e k)^2)] at h
  exact h

private lemma add_avg {A : Type*} [Fintype A] (p f g : A → ℝ) (c : ℝ) :
    avg p (fun i => c * (f i + g i)) = c * (avg p f + avg p g) := by
  unfold avg
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

private lemma scale_avg {A : Type*} [Fintype A] (p f : A → ℝ) (c : ℝ) :
    avg p (fun i => c * f i) = c * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma mono_avg {A : Type*} [Fintype A] {p f g : A → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

/-- The third mask avoids both independent masks. The mass bound is needed
only when both independent masks have positive mass. -/
lemma bridge_bound (e : Y → ℝ) (ν : W → ℝ) (U : W → Y → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i z, 0 ≤ U i z) {L B : ℝ}
    (i j : W) (hbi : (∑ z, U i z) ≤ B) (hbj : (∑ z, U j z) ≤ B)
    (hl : (∑ z, U i z) ≠ 0 → (∑ z, U j z) ≠ 0 →
      L ≤ avg ν (fun k => ∑ z, U k z)) :
    L * diffSq e (U i) (U j) ≤
      2 * B * (avg ν (fun k => diffSq e (U i) (U k)) +
        avg ν (fun k => diffSq e (U j) (U k))) := by
  have hn := diffSq_nonneg e (hu i) (hu j)
  have hz (a : W) (ha : ∑ z, U a z = 0) : ∀ z, U a z = 0 :=
    fun z => le_antisymm ((single_le_sum (f := U a) (fun x _ => hu a x) (mem_univ z)).trans_eq ha)
      (hu a z)
  have h : L * diffSq e (U i) (U j) ≤
      avg ν (fun k => ∑ z, U k z) * diffSq e (U i) (U j) := by
    by_cases hi : ∑ z, U i z = 0
    · simp [diffSq, hz i hi]
    by_cases hj : ∑ z, U j z = 0
    · simp [diffSq, hz j hj]
    exact mul_le_mul_of_nonneg_right (hl hi hj) hn
  refine h.trans ?_
  rw [← add_avg, mul_comm, ← scale_avg]
  refine mono_avg hν fun k => ?_
  rw [mul_comm]
  refine (change_base e (U i) (U j) (U k) (hu i) (hu j) (hu k)).trans ?_
  rw [mul_add, mul_assoc, mul_assoc 2 B]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbj
      (diffSq_nonneg _ (hu i) (hu k))) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbi
      (diffSq_nonneg _ (hu j) (hu k))) (by norm_num))

theorem triple_bound (e : Y → ℝ) (μ : W → ℝ) (U : W → Y → ℝ)
    (bridge : W → W → W → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hk : ∀ i j k, 0 ≤ bridge i j k)
    (hu : ∀ i z, 0 ≤ U i z) {L B M : ℝ} (hb : ∀ i, (∑ z, U i z) ≤ B)
    (hl : ∀ i j, (∑ z, U i z) ≠ 0 → (∑ z, U j z) ≠ 0 →
      L ≤ avg (bridge i j) (fun k => ∑ z, U k z))
    (h₁ : (avg μ fun i => avg μ fun j =>
      avg (bridge i j) fun k => diffSq e (U i) (U k)) = M)
    (h₂ : (avg μ fun i => avg μ fun j =>
      avg (bridge i j) fun k => diffSq e (U j) (U k)) = M) :
    L * diffSq e (fun z => avg μ (fun i => U i z)) (fun z => avg μ (fun i => U i z)) ≤
      4 * B * M := by
  have h := mono_avg hμ fun i => mono_avg hμ fun j =>
    bridge_bound e (bridge i j) U (hk i j) hu i j (hb i) (hb j) (hl i j)
  have split (f g : W → ℝ) : avg μ (fun i => f i + g i) = avg μ f + avg μ g := by
    simp only [avg, mul_add, sum_add_distrib]
  simp only [scale_avg, split] at h
  rw [independent]
  rw [h₁,h₂] at h
  exact h.trans_eq (by ring)

lemma diffSq_eq (e u : Y → ℝ) (m : ℝ) (hm : avg u (fun y => e y - m) = 0) :
    diffSq e u u = 2 * (∑ y, u y) * avg u (fun y => (e y - m) ^ 2) := by
  let v : Y → ℝ := fun y => e y - m
  have row (z : Y) :
      ∑ w, u z * u w * (e z - e w)^2 =
        (u z * v z ^ 2) * (∑ w, u w) + u z * avg u (fun w => v w ^ 2) := by
    have h :
        ∑ w, u z * u w * (e z - e w)^2 =
          (u z * v z ^ 2) * (∑ w, u w) + u z * avg u (fun w => v w ^ 2) -
          2 * u z * v z * avg u v := by
      unfold avg
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by unfold v; ring
    rw [h, show avg u v = 0 from hm, mul_zero, sub_zero]
  unfold diffSq
  simp_rw [row]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  unfold avg v
  ring

/-- Here the raw mass is A times the parent probability times the restricted
ratio. The two occurrences of c come from the conditional and marginal
mass bounds, respectively. -/
theorem centered_bound (e p t : Y → ℝ) (A c C q J : ℝ) (u : Y → ℝ)
    (hA : 0 < A) (hc : 0 < c) (hq : 0 < q)
    (hu : ∀ y, 0 ≤ u y) (hmass : ∀ y, A * (p y * t y) = u y)
    (hl : c * q ≤ ∑ y, u y) (hcomp : c * q * diffSq e u u ≤ 4 * (C*q) * (A*q*J)) :
    avg p (fun y => t y * (e y - avg p (fun i => t i * e i) / avg p t)^2) ≤
      2*C/c^2 * J := by
  let m := avg p (fun i => t i * e i) / avg p t
  have hscale (f : Y → ℝ) : avg u f = A * avg p (fun y => t y * f y) := by
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [← hmass]; ring
  have hne : avg p t ≠ 0 := by
    intro he
    have hz : ∑ y, u y = 0 := by
      simpa [avg, he] using (hscale (fun _ => 1)).trans
        (by simp only [mul_one, he, mul_zero])
    exact (lt_of_lt_of_le (mul_pos hc hq) hl).ne hz.symm
  have hm : avg u (fun y => e y - m) = 0 := by
    rw [hscale]
    have hs : avg p (fun y => t y * (e y - m)) = avg p (fun y => t y * e y) - avg p t * m :=
      by simp only [avg, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
    rw [hs, show avg p t * m = _ from mul_div_cancel₀ _ hne, sub_self, mul_zero]
  have hn : 0 ≤ avg u (fun y => (e y - m)^2) :=
    sum_nonneg fun y _ => mul_nonneg (hu y) (sq_nonneg _)
  rw [diffSq_eq e u m hm] at hcomp
  have h := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)) hn) (mul_pos hc hq).le).trans hcomp
  rw [hscale] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * q ^ 2 * A by positivity)).mp
  unfold m at h
  linear_combination h

end Endpoint.Masks.Dispersion
