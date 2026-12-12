import Endpoint.PaletteWeightsCore
import Mathlib.Topology.MetricSpace.Contracting

/-! # Fixed points for island weights -/

open Finset
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {I V : Type*}

variable {F : (V → ℝ) → (I → ℝ) → I → ℝ} {c : ℝ}
  {b b' : V → ℝ} {a a' : I → ℝ} {t : ℝ}

/-- Attenuation at a site or an island above its palette threshold. -/
def attenuate (x : ℝ) : ℝ := Real.exp (-max x 0)

lemma attenuate_pos (x : ℝ) : 0 < attenuate x := Real.exp_pos _

lemma attenuate_le (x : ℝ) : attenuate x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right x 0))

lemma attenuate_change (x y : ℝ) : attenuate x ≤ Real.exp |x - y| * attenuate y := by
  unfold attenuate
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh : max y 0 ≤ max x 0 + |x - y| := by
    apply max_le
    · linarith [le_max_left x (0 : ℝ), neg_le_abs (x - y)]
    · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
  linarith

def weightedStep (F : (V → ℝ) → (I → ℝ) → I → ℝ) (b : V → ℝ)
    (a u : I → ℝ) (i : I) : ℝ :=
  attenuate (a i) * F b u i

/-- The solution is independent of the choice of contraction bound. -/
def islandVector (F : (V → ℝ) → (I → ℝ) → I → ℝ) (b : V → ℝ) (a : I → ℝ) : I → ℝ :=
  Classical.epsilon (Function.IsFixedPt (weightedStep F b a))

namespace IsAggregator

variable (h : IsAggregator F c)
include h

lemma step_bound {u u' : I → ℝ} {d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hb : ∀ v, b v ≤ t * b' v) (hu : ∀ j, u j ≤ t * u' j + d)
    (i : I) (hi : a i = a' i) :
    weightedStep F b a u i ≤ t * weightedStep F b' a' u' i + d / 2 := by
  unfold weightedStep
  rw [hi]
  have hh := mul_le_mul_of_nonneg_left (h.compare b b' u u' t d ht hd hb hu i)
    (attenuate_pos (a' i)).le
  have hh' := mul_le_mul_of_nonneg_right (attenuate_le (a' i)) (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2))
  linarith

variable [Fintype I]
open scoped NNReal

theorem contracting (b : V → ℝ) (a : I → ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (weightedStep F b a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have estimate (u v : I → ℝ) :
      weightedStep F b a u i ≤ weightedStep F b a v i + dist u v / 2 := by
    have hu (j : I) : u j ≤ 1 * v j + dist u v := by
      have hd := dist_le_pi_dist u v j
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self _).trans hd]
    simpa using h.step_bound (a := a) (a' := a) zero_le_one dist_nonneg
      (fun j => (one_mul (b j)).symm.le) hu i rfl
  rw [Real.dist_eq]
  norm_num
  have hv := estimate v u
  rw [dist_comm v u] at hv
  exact abs_le.mpr ⟨by linarith, by linarith [estimate u v]⟩

theorem fixed (b : V → ℝ) (a : I → ℝ) :
    Function.IsFixedPt (weightedStep F b a) (islandVector F b a) :=
  Classical.epsilon_spec ⟨_, (h.contracting b a).fixedPoint_isFixedPt⟩

theorem unique {u : I → ℝ} (hu : Function.IsFixedPt (weightedStep F b a) u) :
    u = islandVector F b a :=
  (h.contracting b a).fixedPoint_unique' hu (h.fixed b a)

theorem value (b : V → ℝ) (a : I → ℝ) (i : I) :
    islandVector F b a i = attenuate (a i) * F b (islandVector F b a) i :=
  (congrFun (h.fixed b a) i).symm

theorem value_nonneg (b : V → ℝ) (a : I → ℝ) (i : I) : 0 ≤ islandVector F b a i := by
  rw [h.value b a i]
  exact mul_nonneg (attenuate_pos _).le (h.nonneg _ _ _)

theorem value_le (b : V → ℝ) (a : I → ℝ) (i : I) :
    islandVector F b a i ≤ F b (islandVector F b a) i :=
  (h.value b a i).trans_le (mul_le_of_le_one_left (h.nonneg _ _ _) (attenuate_le _))

theorem value_le_one (a : I → ℝ) (hb : ∀ v, b v ≤ 1) (i : I) :
    islandVector F b a i ≤ 1 := by
  let u := islandVector F b a
  obtain ⟨j, _, hj⟩ := exists_max_image univ u ⟨i, mem_univ _⟩
  by_contra! hi
  have hi' : 1 < u j := hi.trans_le (hj i (mem_univ i))
  have hc := h.compare b b u (fun _ => 1) 1 (u j - 1) zero_le_one
    (sub_nonneg.mpr hi'.le) (fun v => (one_mul _).symm.le)
    (fun k => by linarith [hj k (mem_univ k)]) j
  have hu : u j ≤ F b u j := h.value_le b a j
  linarith [h.upper b (fun _ => 1) hb (fun _ => le_rfl) j, h.small]

theorem rho_le (a : I → ℝ) (hb : ∀ v, b v ≤ 1) (i : I) :
    F b (islandVector F b a) i ≤ c :=
  h.upper _ _ hb (h.value_le_one a hb) i

end IsAggregator
end
end Endpoint.PaletteFloor
