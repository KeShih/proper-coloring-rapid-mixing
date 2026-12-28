import Targets.Chains
import Mathlib.Tactic

/-! Tilting a finite law by a function of one observation. Only the visible
observations keep a conclusion, and their costs do not change. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Pert

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Variance times mass. -/
def vr (w f : X → ℝ) : ℝ := ∑ x, w x * f x ^ 2 - (∑ x, w x * f x) ^ 2 / ∑ x, w x

theorem zero_of_mass {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 0) (x : X) : w x = 0 :=
  (sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp h x (mem_univ x)

theorem mean_mul {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    (∑ x, w x) * ((∑ x, w x * f x) / ∑ x, w x) = ∑ x, w x * f x := by
  by_cases h : ∑ x, w x = 0
  · rw [h, zero_mul]
    exact (sum_eq_zero fun x _ => by rw [zero_of_mass hw h x, zero_mul]).symm
  · exact mul_div_cancel₀ _ h

theorem vr_shift {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) (c : ℝ) :
    ∑ x, w x * (f x - c) ^ 2 =
      vr w f + (∑ x, w x) * ((∑ x, w x * f x) / (∑ x, w x) - c) ^ 2 := by
  have e : ∑ x, w x * (f x - c) ^ 2 =
      ∑ x, w x * f x ^ 2 - 2 * c * (∑ x, w x * f x) + c ^ 2 * ∑ x, w x := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  have hm := mean_mul hw f
  unfold vr
  set M := ∑ x, w x
  set F := ∑ x, w x * f x
  have : F ^ 2 / M = M * (F / M) ^ 2 := by
    by_cases h : M = 0
    · simp [h]
    · field_simp
  rw [this]
  linear_combination (2 * c) * hm

theorem vr_le {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) (c : ℝ) :
    vr w f ≤ ∑ x, w x * (f x - c) ^ 2 := by
  rw [vr_shift hw]
  linarith [mul_nonneg (sum_nonneg fun x (_ : x ∈ univ) => hw x)
    (sq_nonneg ((∑ x, w x * f x) / (∑ x, w x) - c))]

theorem vr_eq {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    vr w f = ∑ x, w x * (f x - (∑ x, w x * f x) / ∑ x, w x) ^ 2 := by
  rw [vr_shift hw]; ring

theorem vr_nn {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) : 0 ≤ vr w f := by
  rw [vr_eq hw]
  exact sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

theorem vr_congr {w : X → ℝ} {f g : X → ℝ} (h : ∀ x, w x ≠ 0 → f x = g x) :
    vr w f = vr w g := by
  have h1 : ∀ x, w x * f x = w x * g x := fun x => by
    by_cases hx : w x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [h x hx]
  have h2 : ∀ x, w x * f x ^ 2 = w x * g x ^ 2 := fun x => by
    by_cases hx : w x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [h x hx]
  unfold vr
  simp only [h1, h2]

theorem vr_add_const {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) (c : ℝ) :
    vr w (fun x => f x + c) = vr w f := by
  have key : ∀ (f : X → ℝ) (c : ℝ), vr w (fun x => f x + c) ≤ vr w f := by
    intro f c
    refine (vr_le hw _ ((∑ x, w x * f x) / (∑ x, w x) + c)).trans_eq ?_
    rw [vr_eq hw f]
    exact sum_congr rfl fun x _ => by ring
  refine le_antisymm (key f c) ?_
  have := key (fun x => f x + c) (-c)
  simpa using this

theorem vr_const {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (c : ℝ) : vr w (fun _ => c) = 0 := by
  refine le_antisymm ((vr_le hw _ c).trans_eq ?_) (vr_nn hw _)
  simp

/-- Restriction to a class of an observation. -/
def cut (ν : X → ℝ) (cl : X → Y) (c : Y) : X → ℝ := fun x => if cl x = c then ν x else 0

omit [Fintype X] [Fintype Y] in
theorem cut_nn {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (cl : X → Y) (c : Y) (x : X) :
    0 ≤ cut ν cl c x := by unfold cut; split_ifs; exacts [hν x, le_rfl]

theorem sum_cut (ν f : X → ℝ) (cl : X → Y) :
    ∑ x, ν x * f x = ∑ c, ∑ x, cut ν cl c x * f x := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [cut, ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

omit [Fintype Y] in
theorem cut_congr (ν : X → ℝ) (cl : X → Y) (c : Y) (f : X → Y → ℝ) :
    ∑ x, cut ν cl c x * f x (cl x) = ∑ x, cut ν cl c x * f x c := by
  refine sum_congr rfl fun x _ => ?_
  unfold cut
  split_ifs with h
  · rw [h]
  · rw [zero_mul, zero_mul]

theorem tilt {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (cl : X → Y) {ω : Y → ℝ} {α K : ℝ}
    (h1 : ∀ c, 1 - α ≤ ω c) (h2 : ∀ c, ω c ≤ 1) (hα : α < 1) (hK : 1 < K)
    (hαK : α * K ≤ 1) (G R : X → ℝ)
    (hin : ∀ c, vr (cut ν cl c) G ≤ ∑ x, cut ν cl c x * R x)
    (hout : ∀ v : Y → ℝ, vr ν (fun x => G x + v (cl x)) ≤
      ∑ x, ν x * R x + K * ∑ x, ν x * v (cl x) ^ 2) :
    vr (fun x => ω (cl x) * ν x) G ≤ ∑ x, ω (cl x) * ν x * R x := by
  have hK' : 0 < K - 1 := by linarith
  set m := (∑ x, ν x * G x) / ∑ x, ν x with hm
  let M : Y → ℝ := fun c => ∑ x, cut ν cl c x
  let h : Y → ℝ := fun c => (∑ x, cut ν cl c x * G x) / (M c) - m
  let Q : Y → ℝ := fun c => vr (cut ν cl c) G - ∑ x, cut ν cl c x * R x
  have hM : ∀ c, 0 ≤ M c := fun c => sum_nonneg fun x _ => cut_nn hν cl c x
  have hMsum : ∑ x, ν x = ∑ c, M c := by
    have := sum_cut ν (fun _ => 1) cl
    simpa using this
  have hshift : ∀ c t, ∑ x, cut ν cl c x * (G x + t - m) ^ 2 =
      vr (cut ν cl c) G + M c * (h c + t) ^ 2 := by
    intro c t
    have := vr_shift (cut_nn hν cl c) G (m - t)
    rw [show h c + t = (∑ x, cut ν cl c x * G x) / (M c) - (m - t) by simp only [h]; ring, ← this]
    exact sum_congr rfl fun x _ => by ring
  have hzero : ∑ c, M c * h c = 0 := by
    have e : ∀ c, M c * h c = ∑ x, cut ν cl c x * G x - m * M c := fun c => by
      simp only [h, mul_sub]
      rw [mean_mul (cut_nn hν cl c)]; ring
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [← sum_cut, ← hMsum, hm, mul_comm, mean_mul hν, sub_self]
  -- Test with a multiple of the conditional mean.
  have htest : ∑ c, (Q c + M c * h c ^ 2 * (K / (K-1))) ≤ 0 := by
    have h3 := hout (fun c => h c / (K-1))
    have e0 : ∑ x, ν x * (h (cl x) / (K-1)) = 0 := by
      rw [sum_cut ν _ cl]
      simp only [cut_congr ν cl _ (fun _ c => h c / (K-1)), ← sum_mul]
      have : ∀ c, (∑ x, cut ν cl c x) * (h c / (K-1)) = M c * h c / (K-1) := fun c => by
        simp only [M]; ring
      simp only [this, ← sum_div, hzero, zero_div]
    have e1 : (∑ x, ν x * (G x + h (cl x) / (K-1))) / ∑ x, ν x = m := by
      simp only [mul_add, sum_add_distrib]
      rw [e0, add_zero]
    rw [vr_eq hν, e1, sum_cut ν _ cl, sum_cut ν R cl, sum_cut ν (fun x => (h (cl x)/(K-1))^2) cl,
      mul_sum, ← sum_add_distrib] at h3
    have h4 : ∀ c, ∑ x, cut ν cl c x * (G x + h (cl x) / (K-1) - m)^2 =
        vr (cut ν cl c) G + M c * (h c + h c / (K-1)) ^ 2 := fun c => by
      rw [cut_congr ν cl c (fun x c => (G x + h c / (K-1) - m)^2), hshift]
    have h5 : ∀ c, ∑ x, cut ν cl c x * (h (cl x) / (K-1))^2 = M c * (h c / (K-1))^2 := fun c => by
      rw [cut_congr ν cl c (fun x c => (h c / (K-1))^2), ← sum_mul]
    simp only [h4, h5] at h3
    rw [← sub_nonpos, ← sum_sub_distrib] at h3
    refine le_of_eq_of_le (sum_congr rfl fun c _ => ?_) h3
    simp only [Q]
    field_simp
    ring
  have hall : ∑ x, ω (cl x) * ν x * (G x - m)^2 - ∑ x, ω (cl x) * ν x * R x =
      ∑ c, ω c * (Q c + M c * h c ^ 2) := by
    have e : ∀ f : X → ℝ, ∑ x, ω (cl x) * ν x * f x = ∑ c, ω c * ∑ x, cut ν cl c x * f x := by
      intro f
      have : ∀ x, ω (cl x) * ν x * f x = ν x * (ω (cl x) * f x) := fun x => by ring
      simp only [this]
      rw [sum_cut ν _ cl]
      refine sum_congr rfl fun c _ => ?_
      rw [cut_congr ν cl c (fun x c => ω c * f x), mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [e, e, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    have := hshift c 0
    simp only [add_zero] at this
    rw [this]; simp only [Q]; ring
  have hω : ∀ x, 0 ≤ ω (cl x) * ν x := fun x => mul_nonneg (by linarith [h1 (cl x)]) (hν x)
  refine (vr_le hω G m).trans (sub_nonpos.mp (hall.trans_le ?_))
  have hfin : ∑ c, ω c * (Q c + M c * h c ^ 2) ≤
      ∑ c, (1-α) * (Q c + M c * h c ^ 2 * (K / (K-1))) := by
    refine sum_le_sum fun c _ => ?_
    have hQ : Q c ≤ 0 := sub_nonpos.mpr (hin c)
    have hP : 0 ≤ M c * h c ^ 2 := mul_nonneg (hM c) (sq_nonneg _)
    have h6 : 1 ≤ (1-α) * (K / (K-1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hK']; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h6 hP, mul_le_mul_of_nonneg_right (h2 c) hP,
      mul_le_mul_of_nonpos_right (h1 c) hQ]
  refine hfin.trans ?_
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) htest

/-! ### The variance of the statements -/

variable {n q : ℕ}

theorem var_eq {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (f : Weight n q) :
    var W f = vr W f / mass W := by
  have e : expect W f = (∑ x, W x * f x) / ∑ x, W x := by
    unfold expect prob mass
    rw [sum_div]
    exact sum_congr rfl fun x _ => by ring
  unfold var
  rw [e, vr_eq hW]
  refine Eq.trans ?_ (sum_div _ _ _).symm
  exact sum_congr rfl fun x _ => by unfold prob; ring

end Forest.Pert
