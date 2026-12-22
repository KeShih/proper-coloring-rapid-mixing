import Optimal.Base
import Potts.Jerrum.HardMixing
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Comparing entropy losses under entrywise kernel domination -/

open ColoringFiveQuarters Finset

namespace Optimal

/-- If every row of `M` contains a fraction `κ` of the corresponding row of `H`,
then a step of `M` dissipates at least `κ` times the entropy lost in a step of `H`. -/
lemma ent_minorize {α : Type} [DecidableEq α] {X : Finset α} {M H : α → α → ℝ} {κ : ℝ}
    (hM : IsRevPSDChain X M) (hH : IsRevPSDChain X H) (hk : 0 < κ) (_hk1 : κ < 1)
    (hle : ∀ x ∈ X, ∀ y ∈ X, κ * H x y ≤ M x y) (f : α → ℝ) (hf : ∀ x ∈ X, 0 ≤ f x) :
    ent X (markovApply X M f) ≤ κ * ent X (markovApply X H f) + (1 - κ) * ent X f := by
  let R := fun x y => M x y - κ * H x y
  let p := fun y => phi (f y)
  have residual (g : α → ℝ) (x : α) :
      (∑ y ∈ X, R x y * g y) = markovApply X M g x - κ * markovApply X H g x := by
    simp only [R, sub_mul, mul_assoc, sum_sub_distrib, markovApply, mul_sum]
  have pointwise : ∀ x ∈ X, phi (markovApply X M f x) ≤
      κ * phi (markovApply X H f x) + (markovApply X M p x - κ * markovApply X H p x) := by
    intro x hx
    have hR : ∀ y ∈ X, 0 ≤ R x y := fun y hy => sub_nonneg.mpr (hle x hx y hy)
    have hsum : κ + ∑ y ∈ X, R x y = 1 := by
      simp only [R, sum_sub_distrib, ← mul_sum, hM.row_sum x hx, hH.row_sum x hx]
      ring
    have hpos : 0 ≤ markovApply X H f x :=
      sum_nonneg fun y hy => mul_nonneg (hH.nonneg x hx y hy) (hf y hy)
    have hj := Real.convexOn_mul_log.map_add_sum_le (p := f) (q := markovApply X H f x)
      hR hsum hf hk.le hpos
    change phi (κ * markovApply X H f x + ∑ y ∈ X, R x y * f y) ≤
      κ * phi (markovApply X H f x) + ∑ y ∈ X, R x y * p y at hj
    rw [residual f, residual p, add_sub_cancel] at hj
    exact hj
  have h := finE_mono X pointwise
  rw [finE_add, finE_smul, finE_sub, finE_smul, finE_markovApply hM.row_sum hM.symm,
    finE_markovApply hH.row_sum hH.symm] at h
  unfold ent
  rw [finE_markovApply hM.row_sum hM.symm, finE_markovApply hH.row_sum hH.symm]
  dsimp only [p] at h
  linarith only [h]

end Optimal
