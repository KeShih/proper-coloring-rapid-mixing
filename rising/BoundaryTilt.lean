import RowProjection

/-!
# Changing one boundary argument

If a positive likelihood ratio ranges between l² and r², its total
variation effect is at most (r-l)/(r+l). The squared notation avoids
making any rationality assumption on the square roots.
-/

open Finset Function
noncomputable section
namespace Rising.Rows
variable {X I Y : Type*} [Fintype X] [Fintype I] [DecidableEq Y]

variable {μ W : X → ℝ} {l r : ℝ}

def rise (μ W : X → ℝ) := ∑ x, μ x * max (W x - mean μ W) 0
def changed (μ W : X → ℝ) (x : X) := μ x * W x / mean μ W

theorem Law.between (h : Law μ) (hb : ∀ x, l^2 ≤ W x ∧ W x ≤ r^2) :
    l^2 ≤ mean μ W ∧ mean μ W ≤ r^2 := by
  have he (a : ℝ) : ∑ i, μ i*a = a := by rw [← sum_mul,h.prob,one_mul]
  constructor
  · exact (he _).symm.le.trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hb i).1 (h.pos i).le)
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (h.pos i).le).trans (he _).le

theorem Law.variation (h : Law μ) (hl : 0 < l) (hr : l ≤ r)
    (hb : ∀ x, l^2 ≤ W x ∧ W x ≤ r^2) :
    rise μ W / mean μ W ≤ (r-l)/(r+l) := by
  obtain ⟨hm₁,hm₂⟩ := h.between hb
  have hpos := lt_of_lt_of_le (sq_pos_of_pos hl) hm₁
  rcases hr.eq_or_lt with he|he
  · subst r
    have hz : rise μ W = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [max_eq_right (sub_nonpos.mpr ((hb i).2.trans hm₁)),mul_zero]
    simp [hz]
  have hd : 0 < r^2-l^2 := by nlinarith
  have hu (i : X) : max (W i - mean μ W) 0 * (r^2-l^2) ≤
      (r^2-mean μ W)*(W i-l^2) := by
    rcases le_total (W i) (mean μ W) with hw|hw
    · rw [max_eq_right (sub_nonpos.mpr hw),zero_mul]
      exact mul_nonneg (sub_nonneg.mpr hm₂) (sub_nonneg.mpr (hb i).1)
    · rw [max_eq_left (sub_nonneg.mpr hw)]
      linarith only [mul_nonneg (sub_nonneg.mpr hm₁) (sub_nonneg.mpr (hb i).2)]
  have hh : rise μ W * (r^2-l^2) ≤ (r^2-mean μ W)*(mean μ W-l^2) := by
    calc
      _ ≤ ∑ i, μ i * ((r^2-mean μ W)*(W i-l^2)) := by
        rw [rise,sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu i) (h.pos i).le
      _ = (r^2-mean μ W) * ∑ i, μ i * (W i-l^2) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,h.prob,one_mul,mean]
  have he₂ : rise μ W * (r^2-l^2) ≤ mean μ W * (r-l)^2 := by
    linarith only [hh,sq_nonneg (mean μ W-r*l)]
  rw [div_le_div_iff₀ hpos (by linarith)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  linarith only [he₂]

theorem Law.tilted (h : Law μ) (hl : 0 < l) (hb : ∀ x, l^2 ≤ W x ∧ W x ≤ r^2) :
    Law (changed μ W) where
  pos i := div_pos (mul_pos (h.pos i) ((sq_pos_of_pos hl).trans_le (hb i).1))
    ((sq_pos_of_pos hl).trans_le (h.between hb).1)
  prob := by
    unfold changed
    rw [← sum_div]
    exact div_self ((sq_pos_of_pos hl).trans_le (h.between hb).1).ne'

theorem Law.change_osc (h : Law μ) (hl : 0 < l) (hr : l ≤ r)
    (hb : ∀ x, l^2 ≤ W x ∧ W x ≤ r^2)
    (g : X → ℝ) {u : ℝ} (hu : 0 ≤ u) (hg : osc g u) :
    mean (changed μ W) g - mean μ g ≤ (r-l)/(r+l)*u := by
  classical
  have hne : (univ : Finset X).Nonempty := by
    by_contra h₁
    have hv := h.prob
    rw [not_nonempty_iff_eq_empty.mp h₁,sum_empty] at hv
    norm_num at hv
  obtain ⟨i,_,hi⟩ := exists_min_image univ g hne
  have hm := (sq_pos_of_pos hl).trans_le (h.between hb).1
  have hh (x) : (W x-mean μ W)*(g x-g i) ≤ max (W x-mean μ W) 0*u :=
    mul_le_mul (le_max_left _ _) (hg x i) (sub_nonneg.mpr (hi x (mem_univ _))) (le_max_right _ _)
  have hw : mean (changed μ W) g - mean μ g =
      ∑ x, μ x * ((W x-mean μ W)*(g x-g i))/mean μ W := by
    have hₜ := h.tilted hl hb
    have hsub (v : X → ℝ) (hv : Law v) :
        mean v (fun x => g x - g i) = mean v g - g i := by
      unfold mean
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hv.prob,one_mul]
    rw [← sub_sub_sub_cancel_right _ _ (g i),← hsub _ hₜ,← hsub _ h]
    unfold mean
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    change μ x * W x / mean μ W * (g x-g i) - μ x * (g x-g i) =
      μ x * ((W x-mean μ W)*(g x-g i))/mean μ W
    field_simp
  rw [hw]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.variation hl hr hb) hu)
  rw [rise,sum_div,sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh x) (h.pos x).le) hm.le
  exact hc.trans (le_of_eq (by ring))

end Rising.Rows
end
