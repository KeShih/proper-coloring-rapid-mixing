import RowConditioning

/-!
# Weighted oscillation and the sum of projections

Each coordinate can represent an arbitrary tuple. The path matrix B need
not be symmetric. Its weighted row sums bound the explained variance.
-/

open Finset Function
noncomputable section
namespace Rising.Rows
variable {X I Y : Type*} [Fintype X] [Fintype I] [DecidableEq Y]

def osc (f : X → ℝ) (u : ℝ) : Prop := ∀ x y, f x - f y ≤ u

def pathBound (μ : X → ℝ) (A : I → X → Y) (B : I → I → ℝ) : Prop :=
  ∀ i j (g : X → ℝ) (u : ℝ), 0 ≤ u →
    (∀ x y, A j x = A j y → g x = g y) → osc g u →
    osc (cond μ (A i) g) (B i j * u)

def rowBound (d w : I → ℝ) (B : I → I → ℝ) (D : ℝ) : Prop :=
  ∀ i, (∑ j, d j * w j * B i j) ≤ D * w i

def within (μ : X → ℝ) (A : I → X → Y) (w : I → ℝ) (f : X → ℝ) (c : ℝ) : Prop :=
  ∀ i, osc (project μ (A i) f) (c * w i)

def op (μ : X → ℝ) (A : I → X → Y) (d : I → ℝ) (f : X → ℝ) (x : X) :=
  ∑ i, d i * project μ (A i) f x

variable {μ : X → ℝ} {A : I → X → Y} {d w : I → ℝ} {B : I → I → ℝ} {D : ℝ}

theorem initial (μ : X → ℝ) (A : I → X → Y) (hw : ∀ i, 0 < w i) (f : X → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ within μ A w f c := by
  classical
  let h : I × X × X → ℝ := fun z =>
    |project μ (A z.1) f z.2.1 - project μ (A z.1) f z.2.2| / w z.1
  have hh (z) (_ : z ∈ univ) : 0 ≤ h z := div_nonneg (abs_nonneg _) (hw _).le
  refine ⟨∑ z, h z,sum_nonneg hh,?_⟩
  intro i x y
  have hle : h (i,x,y) ≤ ∑ z, h z := single_le_sum (f := h) hh (mem_univ (i,x,y))
  have hq : |project μ (A i) f x - project μ (A i) f y| / w i ≤ ∑ z, h z := hle
  exact (le_abs_self _).trans ((div_le_iff₀ (hw i)).mp hq)

theorem step (hp : pathBound μ A B) (hr : rowBound d w B D)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 < w i) (f : X → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : within μ A w f c) :
    within μ A w (op μ A d f) (c * D) := by
  have he (i x) : cond μ (A i) (op μ A d f) x =
      ∑ j, d j * cond μ (A i) (project μ (A j) f) x := by
    unfold cond op
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  intro i x y
  change (cond μ (A i) (op μ A d f) x - _) - (cond μ (A i) (op μ A d f) y - _) ≤ _
  rw [sub_sub_sub_cancel_right,he,he,← sum_sub_distrib]
  calc
    _ ≤ ∑ j, c * (d j*w j*B i j) := by
      refine sum_le_sum fun j _ => ?_
      have hu := hp i j _ _ (mul_nonneg hc (hw j).le)
        (fun a b h => same μ f h) (hf j) x y
      linarith only [mul_le_mul_of_nonneg_left hu (hd j)]
    _ ≤ _ := by rw [← mul_sum,mul_assoc]; exact mul_le_mul_of_nonneg_left (hr i) hc

theorem Law.osc_abs (h : Law μ) (f : X → ℝ) {u : ℝ}
    (hm : mean μ f = 0) (ho : osc f u) (x : X) : |f x| ≤ u := by
  have hu : ∑ y, μ y * (f x - f y) ≤ ∑ y, μ y * u :=
    sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ho x y) (h.pos y).le)
  have hl : ∑ y, μ y * (f y - f x) ≤ ∑ y, μ y * u :=
    sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ho y x) (h.pos y).le)
  unfold mean at hm
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.prob,one_mul,hm,zero_sub,sub_zero] at hl hu
  exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

theorem Law.abs_op (h : Law μ) (hd : ∀ i, 0 ≤ d i) (f : X → ℝ) (x : X)
    {c : ℝ} (hf : within μ A w f c) :
    |op μ A d f x| ≤ c * ∑ j, d j*w j := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (hd j)]
  have hj : |project μ (A j) f x| ≤ c * w j := h.osc_abs _ (h.mean_center _) (hf j) x
  linarith only [mul_le_mul_of_nonneg_left hj (hd j)]

theorem dot_op (μ : X → ℝ) (A : I → X → Y) (d : I → ℝ) (f g : X → ℝ) :
    dot μ f (op μ A d g) = ∑ i, d i * dot μ f (project μ (A i) g) := by
  unfold dot op
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Law.op_symm (h : Law μ) (A : I → X → Y) (d : I → ℝ) (f g : X → ℝ) :
    dot μ f (op μ A d g) = dot μ (op μ A d f) g := by
  rw [dot_symm μ (op _ _ _ _) g,dot_op,dot_op]
  exact sum_congr rfl fun i _ => by rw [h.proj_symm (A i) f g,dot_symm μ g]

theorem Law.form_bound (h : Law μ) (hp : pathBound μ A B) (hr : rowBound d w B D)
    (hD : 0 < D) (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 < w i) (f : X → ℝ) :
    dot μ f (op μ A d f) ≤ D * dot μ f f := by
  obtain ⟨c,hc,hf⟩ := initial μ A hw f
  have grow (n : ℕ) : within μ A w ((op μ A d)^[n] f) (c * D^n) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ,← mul_assoc]
      exact step hp hr hd hw _ (by positivity) ih
  apply power_bound μ h.pos _ (h.op_symm A d) f hD
  refine ⟨(∑ i, |μ i*f i|)*c*(∑ j, d j*w j),fun n => ?_⟩
  rw [iterate_succ_apply',sum_mul,sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h.abs_op hd _ i (grow n)) (abs_nonneg _)).trans
    (le_of_eq (by ring))

/-- A weighted path estimate for oscillations bounds the sum of
variances explained by observations, including overlapping ones. -/
theorem Law.projection (h : Law μ) (hp : pathBound μ A B) (hr : rowBound d w B D)
    (hD : 0 < D) (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 < w i) (f : X → ℝ) :
    (∑ i, d i * variance μ (cond μ (A i) f)) ≤ D * variance μ f := by
  have h₁ := h.form_bound hp hr hD hd hw (center μ f)
  rw [dot_op] at h₁
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h₁
  intro i _
  rw [h.inner_proj,h.proj_center]
  rfl

end Rising.Rows
end
