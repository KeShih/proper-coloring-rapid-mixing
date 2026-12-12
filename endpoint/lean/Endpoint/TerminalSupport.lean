import Endpoint.TerminalIndex

/-! # Restricting a finite lift to its positive support -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint

universe u

structure JointExperiment (W H P X : Type u) [Fintype W] [Fintype H] [Fintype P] where
  branch : W → H → ℝ
  kernel : H → W → P → ℝ
  output : H → W → X
  value : H → X → ℝ
  nonneg : ∀ w h, 0 ≤ branch w h
  kernel_nonneg : ∀ h w z, 0 ≤ kernel h w z
  total : ∀ h w, ∑ z, kernel h w z = 1

namespace JointExperiment

variable {W H P X : Type u} [Fintype W] [Fintype H] [Fintype P]
    (D : JointExperiment W H P X)

def mass (t : W × H × P) : ℝ := D.branch t.1 t.2.1 * D.kernel t.2.1 t.1 t.2.2

abbrev Support := {t : W × H × P // 0 < D.mass t}

def lift : Routing.Lift W D.Support where
  base t := t.val.1
  F t := D.value t.val.2.1 (D.output t.val.2.1 t.val.1)
  joint t := D.mass t.val
  nonneg t := t.property.le

theorem sum_lift (g : W → H → P → ℝ) :
    ∑ t : D.Support, D.lift.joint t * g t.val.1 t.val.2.1 t.val.2.2 =
      ∑ w, ∑ h, ∑ z, D.branch w h * D.kernel h w z * g w h z := by
  let f (t : W × H × P) := D.mass t * g t.1 t.2.1 t.2.2
  have h : ∑ t : D.Support, f t.val = ∑ t, f t := by
    refine Fintype.sum_of_injective (fun t : D.Support => t.val) Subtype.val_injective
      (fun t => f t.val) f ?_ ?_
    · intro t ht
      have hz : D.mass t = 0 := le_antisymm
        (le_of_not_gt fun he => ht ⟨⟨t, he⟩,rfl⟩)
        (mul_nonneg (D.nonneg _ _) (D.kernel_nonneg _ _ _))
      simp [f,hz]
    · intro t
      rfl
  change ∑ t : D.Support, f t.val = _
  rw [h, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

theorem load [DecidableEq W] (x : W) :
    Routing.load D.lift.joint D.lift.base x = ∑ h, D.branch x h := by
  have he := D.sum_lift (fun w _ _ => if w = x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  refine he.trans ?_
  rw [sum_eq_single x]
  · exact sum_congr rfl fun h _ => by simp [← mul_sum,D.total]
  · intro y _ hy
    simp [hy]
  · simp

theorem history_sum (a : H) (g : W → ℝ) :
    ∑ t : D.Support with t.val.2.1 = a, D.lift.joint t * g (D.lift.base t) =
      ∑ w, D.branch w a * g w := by
  have he := D.sum_lift (fun w h _ => if h = a then g w else 0)
  rw [sum_filter]
  simp only [mul_ite, mul_zero] at he
  refine he.trans ?_
  exact sum_congr rfl fun w _ => by
    rw [sum_eq_single a]
    · simp [← sum_mul,← mul_sum,D.total]
    · intro b _ h
      simp [h]
    · simp

end JointExperiment
end Endpoint
