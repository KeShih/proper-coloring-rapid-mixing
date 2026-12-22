import Mathlib

/-!
# Loss of posterior variance under reports

For a directed transition into y the average of the test under the
incoming flux is the posterior mean at y. This holds separately for
each incoming edge even when y has several predecessors.
-/

open Finset
noncomputable section
namespace Rising.Flow

variable {Y E : Type*} [Fintype Y] [Fintype E] [DecidableEq Y]

def divg (a b : E → Y) (w : E → ℝ) (y : Y) :=
  ∑ e, ((if y = b e then w e else 0) - (if y = a e then w e else 0))

theorem summation (a b : E → Y) (w : E → ℝ) (g : Y → ℝ) :
    ∑ y, g y * divg a b w y = ∑ e, w e * (g (b e) - g (a e)) := by
  unfold divg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

def ratio (P M : Y → ℝ) (y : Y) := M y / P y

def loss (a b : E → Y) (w : E → ℝ) (m : Y → ℝ) :=
  ∑ e, w e * (m (b e)-m (a e))^2

theorem dissipation (a b : E → Y) (w : E → ℝ) (m : Y → ℝ) :
    (∑ y, (2*m y * divg a b (fun e => w e * m (b e)) y -
      (m y)^2 * divg a b w y)) = loss a b w m := by
  rw [sum_sub_distrib, summation a b _ (fun y => 2*m y),
    summation a b _ (fun y => m y ^ 2), ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- The second moment B of the test stays fixed as the report law evolves.
P and M are the unnormalised zeroth and first moments of each posterior. -/
def residual (B : ℝ) (P M : ℝ → Y → ℝ) (t : ℝ) :=
  B - ∑ y, (M t y)^2 / P t y

theorem derivative (a b : E → Y) (w : E → ℝ) (P M : ℝ → Y → ℝ)
    (B t : ℝ) (hpos : ∀ y, 0 < P t y)
    (hp : ∀ y, HasDerivAt (fun s => P s y) (divg a b w y) t)
    (hm : ∀ y, HasDerivAt (fun s => M s y)
      (divg a b (fun e => w e * ratio (P t) (M t) (b e)) y) t) :
    HasDerivAt (residual B P M) (-loss a b w (ratio (P t) (M t))) t := by
  let m := ratio (P t) (M t)
  let v := fun e => w e * m (b e)
  have hy (y : Y) : HasDerivAt (fun s => (M s y)^2 / P s y)
      (2*m y * divg a b v y - (m y)^2 * divg a b w y) t := by
    have hh := ((hm y).pow 2).div (hp y) (hpos y).ne'
    convert! hh using 1
    dsimp [v,m,ratio]
    have hpy := hpos y
    field_simp
  have hsum := HasDerivAt.fun_sum (u := univ) fun y _ => hy y
  rw [dissipation a b w m] at hsum
  have hc := (hasDerivAt_const t B).sub hsum
  rw [zero_sub] at hc
  exact hc

end Rising.Flow
end
