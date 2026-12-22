import BoundaryTilt

/-!
# Joint laws consistent with single-coordinate ratio intervals

The two joint laws need not agree on any of their marginals. Conditional
odds for all one-coordinate changes are sufficient. The alphabets can
depend on the coordinate.
-/

open Finset Real
open Rising.Rows
noncomputable section
namespace Rising.Intervals

variable {I : Type*} {D : I → Type*}

theorem telescope (g : (∀ i, D i) → ℝ) (w : I → ℝ)
    (local_bound : ∀ i (x y : ∀ j, D j), (∀ j, j ≠ i → x j = y j) →
      g x - g y ≤ w i)
    (S : Finset I) (x y : ∀ i, D i) (he : ∀ i ∉ S, x i = y i) :
    g x - g y ≤ ∑ i ∈ S, w i := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have h : x = y := funext fun i => he i (notMem_empty i)
    simp [h]
  | @insert i S hi ih =>
    let z := Function.update x i (y i)
    have h1 : g x - g z ≤ w i :=
      local_bound i x z (fun j hj => by simp [z,hj])
    have h2 : g z - g y ≤ ∑ j ∈ S, w j := by
      refine ih z (fun j hj => ?_)
      by_cases hji : j = i
      · subst j; simp [z]
      · simpa [z,hji] using he j (by simp [hji,hj])
    rw [sum_insert hi]
    linarith only [h1,h2]

variable [Fintype I]

/-- Any two admissible joint laws have bounded projective diameter. -/
theorem joint (p q : (∀ i, D i) → ℝ) (w : I → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hint : ∀ i (x y : ∀ j, D j), (∀ j, j ≠ i → x j = y j) →
      ∃ l u : ℝ, 0 < l ∧ l ≤ p x / p y ∧ p x / p y ≤ u ∧
        l ≤ q x / q y ∧ q x / q y ≤ u ∧ log u - log l ≤ w i) :
    osc (fun x => log (q x / p x)) (∑ i, w i) := by
  intro x y
  refine telescope (fun a => log (q a / p a)) w ?_ univ x y (by simp)
  intro i a b he
  obtain ⟨l,u,hl,hlp,_,_,huq,hw⟩ := hint i a b he
  have h1 := log_le_log hl hlp
  have h2 := log_le_log (div_pos (hq a) (hq b)) huq
  rw [Real.log_div (hp a).ne' (hp b).ne'] at h1
  rw [Real.log_div (hq a).ne' (hq b).ne'] at h2
  rw [Real.log_div (hq a).ne' (hp a).ne',Real.log_div (hq b).ne' (hp b).ne']
  linarith only [h1,h2,hw]

end Rising.Intervals
end

