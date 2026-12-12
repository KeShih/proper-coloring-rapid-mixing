import Endpoint.Insertion
import Endpoint.ScoreCost

/-! # Tree differences of raw report scores -/

namespace Endpoint.ScoreDiff
open Finset Insertion Masks
noncomputable section

variable {X Y T : Type*} [Fintype X] [Fintype Y]

/-- Active inversions of one child, with k the marked live-slot count. -/
structure Moves (X T : Type*) [Fintype X] where
  law : Law X
  trees : X → Finset T
  flip : X → T → X
  k : X → T → ℝ
  nonneg : ∀ x t, 0 ≤ k x t

namespace Moves

variable (M : Moves X T)

def edges (f : X → X → ℝ → ℝ) : ℝ :=
  M.law.mean fun x => ∑ t ∈ M.trees x, f x (M.flip x t) (M.k x t)

def cost (H : X → ℝ) := M.edges fun x z k => (H z - H x) ^ 2 / k

def Reversible : Prop :=
  ∀ f : X → X → ℝ → ℝ, M.edges (fun x z k => f z x k) = M.edges f

lemma edges_mono {f g : X → X → ℝ → ℝ}
    (h : ∀ x t, t ∈ M.trees x →
      f x (M.flip x t) (M.k x t) ≤ g x (M.flip x t) (M.k x t)) :
    M.edges f ≤ M.edges g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t ht => h x t ht) (M.law.nonneg x)

lemma edges_add (f g : X → X → ℝ → ℝ) :
    M.edges (fun x z k => f x z k + g x z k) = M.edges f + M.edges g := by
  simp only [edges, Law.mean, sum_add_distrib, mul_add]

lemma edges_mul (a : ℝ) (f : X → X → ℝ → ℝ) :
    M.edges (fun x z k => a * f x z k) = a * M.edges f := by
  simp only [edges, Law.mean, ← mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cost_add (H D : X → ℝ) :
    M.cost (fun x => H x + D x) ≤ 2 * (M.cost H + M.cost D) := by
  unfold cost
  rw [← edges_add, ← edges_mul]
  apply edges_mono
  intro x t _
  rw [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (M.nonneg x t)
  nlinarith only [sq_nonneg ((H (M.flip x t) - H x) - (D (M.flip x t) - D x))]

/-- The second-moment bound for a sharp base correction. -/
lemma correction_cost {q : ℝ} (hr : M.Reversible)
    (hk : ∀ x t, t ∈ M.trees x → M.k x t = 0 ∨ 1 ≤ M.k x t)
    (hcount : ∀ x, ∑ t ∈ M.trees x, M.k x t ≤ q ^ 2) (D : X → ℝ) :
    M.cost D ≤ 4 * q ^ 2 * M.law.second D := by
  let f (x _ : X) (k : ℝ) := k * D x ^ 2
  have hf : M.edges f ≤ q ^ 2 * M.law.second D := by
    unfold edges f Law.second Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    dsimp only
    rw [← sum_mul, mul_left_comm (q ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hcount x) (sq_nonneg _)) (M.law.nonneg x)
  calc
    M.cost D ≤ M.edges (fun x z k => 2 * (f x z k + f z x k)) := by
      apply edges_mono
      intro x t ht
      unfold f
      rcases hk x t ht with h|h
      · simp [h]
      have hp : 0 < M.k x t := by linarith
      rw [div_le_iff₀ hp]
      have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h)
        (add_nonneg (sq_nonneg (D x)) (sq_nonneg (D (M.flip x t))))
      nlinarith only [hh, sq_nonneg (D x + D (M.flip x t))]
    _ ≤ _ := by
      rw [edges_mul, M.edges_add f (fun x z k => f z x k), hr f]
      linarith

/-- One-sided variation of a report score. -/
def lost (d : X → Y → ℝ) (v ℓ : Y → ℝ) (x z : X) : ℝ :=
  ∑ y, max (d x y - d z y) 0 * (v y ^ 2 / ℓ y)

omit [Fintype X] in
private lemma raw_edge (d : X → Y → ℝ) (v ℓ : Y → ℝ) (hℓ : ∀ y, 0 < ℓ y)
    (x z : X) {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hvar : ∑ y, ℓ y * |d z y - d x y| ≤ C * k) :
    (avg (d z) v - avg (d x) v) ^ 2 / k ≤ C * (lost d v ℓ x z + lost d v ℓ z x) := by
  have hd : 0 ≤ ∑ y, |d z y - d x y| * (v y ^ 2 / ℓ y) :=
    sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hℓ y).le)
  have he : lost d v ℓ x z + lost d v ℓ z x =
      ∑ y, |d z y - d x y| * (v y ^ 2 / ℓ y) := by
    unfold lost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [← add_mul]
    congr 1
    rcases le_total (d x y) (d z y) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h), add_zero, neg_sub]
  rw [he]
  rcases hk.eq_or_lt with h|h
  · rw [← h, div_zero]
    exact mul_nonneg hC hd
  rw [div_le_iff₀ h, mul_right_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hvar hd)
  unfold avg
  rw [← sum_sub_distrib]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun y _ => mul_nonneg (hℓ y).le (abs_nonneg _)
  · exact fun y _ => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hℓ y).le)
  · intro y _
    rw [← sub_mul, mul_pow, mul_comm (ℓ y), mul_mul_mul_comm, mul_div_cancel₀ _ (hℓ y).ne',
      ← sq, sq_abs]

def squareMass (d : X → Y → ℝ) (v : Y → ℝ) (x : X) := avg (d x) (fun y => v y ^ 2)

/-- Charge each lost record to its eligible endpoint. Reversibility
then bounds the gain terms by the very same sum. -/
theorem raw_cost (d : X → Y → ℝ) (v ℓ : Y → ℝ) (hℓ : ∀ y, 0 < ℓ y)
    {C q : ℝ} (hr : M.Reversible) (hC : 0 ≤ C)
    (hvar : ∀ x t, t ∈ M.trees x →
      ∑ y, ℓ y * |d (M.flip x t) y - d x y| ≤ C * M.k x t)
    (hlost : ∀ x y, ∑ t ∈ M.trees x, max (d x y - d (M.flip x t) y) 0 ≤
      ℓ y * q * d x y) :
    M.cost (fun x => avg (d x) v) ≤ 2 * C * q * M.law.mean (squareMass d v) := by
  let f (x z : X) (_ : ℝ) := lost d v ℓ x z
  have hf : M.edges f ≤ q * M.law.mean (squareMass d v) := by
    unfold edges Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm q]
    apply mul_le_mul_of_nonneg_left _ (M.law.nonneg x)
    simp only [f, lost, squareMass, avg]
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro y _
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hlost x y)
      (div_nonneg (sq_nonneg _) (hℓ y).le)).trans_eq ?_
    have hy := hℓ y
    field_simp
  have h : M.cost (fun x => avg (d x) v) ≤ M.edges (fun x z k =>
      C * (f x z k + f z x k)) :=
    M.edges_mono fun x t ht => raw_edge d v ℓ hℓ _ _ hC (M.nonneg x t) (hvar x t ht)
  rw [edges_mul, M.edges_add f (fun x z k => f z x k), hr f] at h
  linear_combination h + 2 * mul_le_mul_of_nonneg_left hf hC

lemma multiplier_cost (f φ : X → ℝ) {A B q : ℝ}
    (hB : 0 ≤ B)
    (hcount : ∀ x, ∑ t ∈ M.trees x, M.k x t ≤ q ^ 2)
    (hφ : ∀ x, φ x ^ 2 ≤ A)
    (hΔ : ∀ x t, t ∈ M.trees x → (φ (M.flip x t) - φ x) ^ 2 ≤ B * M.k x t ^ 2) :
    M.cost (fun x => f x * φ x) ≤
      2 * A * M.cost f + 2 * B * (q ^ 2 * M.law.second f) := by
  have hf : M.edges (fun x _ k => k * f x ^ 2) ≤ q ^ 2 * M.law.second f := by
    unfold edges Law.second Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    dsimp only
    rw [← sum_mul, mul_left_comm (q ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hcount x) (sq_nonneg _)) (M.law.nonneg x)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)))
  unfold cost
  rw [← edges_mul, ← edges_mul, ← edges_add]
  apply edges_mono
  intro x t ht
  rcases (M.nonneg x t).eq_or_lt with hk|hk
  · simp [← hk]
  rw [div_le_iff₀ hk, add_mul, mul_assoc (2 * A), div_mul_cancel₀ _ hk.ne']
  have h1 := mul_le_mul_of_nonneg_right (hφ (M.flip x t))
    (sq_nonneg (f (M.flip x t) - f x))
  have h2 := mul_le_mul_of_nonneg_right (hΔ x t ht) (sq_nonneg (f x))
  linear_combination 2 * h1 + 2 * h2 +
    sq_nonneg ((f (M.flip x t) - f x) * φ (M.flip x t) - f x * (φ (M.flip x t) - φ x))

/-- The bounds are on raw masses and the multiplier, independent of v.
The second and third constants bound squared multipliers and squared slopes. -/
structure Estimates (d : X → Y → ℝ) (ℓ : Y → ℝ) (φ : X → ℝ) (q C A B : ℝ) : Prop where
  count : ∀ x, ∑ t ∈ M.trees x, M.k x t ≤ q ^ 2
  nonneg : ∀ x y, 0 ≤ d x y
  full : ∀ x, ∑ y, d x y ≤ C * q
  var : ∀ x t, t ∈ M.trees x →
    ∑ y, ℓ y * |d (M.flip x t) y - d x y| ≤ C * M.k x t
  loss : ∀ x y, ∑ t ∈ M.trees x, max (d x y - d (M.flip x t) y) 0 ≤
    ℓ y * q * d x y
  value : ∀ x, φ x ^ 2 ≤ A
  slope : ∀ x t, t ∈ M.trees x → (φ (M.flip x t) - φ x) ^ 2 ≤ B * M.k x t ^ 2

theorem term_cost (d : X → Y → ℝ) (v ℓ : Y → ℝ) (φ : X → ℝ)
    {A B C q : ℝ} (hr : M.Reversible) (hℓ : ∀ y, 0 < ℓ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (h : M.Estimates d ℓ φ q C A B) :
    M.cost (fun x => avg (d x) v * φ x) ≤
      ((4 * A + 2 * B * q ^ 2) * C * q) * M.law.mean (squareMass d v) := by
  have hf : M.law.second (fun x => avg (d x) v) ≤ C * q * M.law.mean (squareMass d v) := by
    unfold Law.second Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm (C * q)]
    exact mul_le_mul_of_nonneg_left ((avg_sq (h.nonneg x) v).trans
      (mul_le_mul_of_nonneg_right (h.full x)
        (sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (sq_nonneg _)))) (M.law.nonneg x)
  refine (M.multiplier_cost _ _ hB h.count h.value h.slope).trans ?_
  have hg := M.raw_cost d v ℓ hℓ hr hC h.var h.loss
  linear_combination 2 * mul_le_mul_of_nonneg_left hg hA +
    2 * mul_le_mul_of_nonneg_left hf (mul_nonneg hB (sq_nonneg q))

variable {W : Type*} [Fintype W]

lemma edges_avg (p : W → ℝ) (f : W → X → X → ℝ → ℝ) :
    M.edges (fun x z k => avg p (fun w => f w x z k)) =
      avg p (fun w => M.edges (f w)) := by
  have h x : ∑ t ∈ M.trees x, avg p (fun w => f w x (M.flip x t) (M.k x t)) =
      avg p (fun w => ∑ t ∈ M.trees x, f w x (M.flip x t) (M.k x t)) := by
    simp only [avg, mul_sum]
    rw [sum_comm]
  unfold edges Law.mean
  simp_rw [h]
  exact avg_swap M.law.prob p
    (fun x w => ∑ t ∈ M.trees x, f w x (M.flip x t) (M.k x t))

lemma cost_avg (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (f : W → X → ℝ) :
    M.cost (fun x => avg p (fun w => f w x)) ≤
      (∑ w, p w) * avg p (fun w => M.cost (f w)) := by
  unfold cost
  rw [← M.edges_avg p (fun w x z k => (f w z - f w x) ^ 2 / k), ← edges_mul]
  apply edges_mono
  intro x t _
  have h := div_le_div_of_nonneg_right
    (avg_sq hp (fun w => f w (M.flip x t) - f w x)) (M.nonneg x t)
  simpa only [avg, mul_sub, sum_sub_distrib, mul_div_assoc, sum_div] using h

end Moves
end
end Endpoint.ScoreDiff
