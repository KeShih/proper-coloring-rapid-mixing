import Targets.Observations
import Mathlib

/-! Finite laws of the target: variance on the support and continuity in the weight. -/

set_option autoImplicit false
open scoped Classical

namespace Forest.NLT
noncomputable section

variable {n q : ℕ}

/-- The total mass times the variance. -/
theorem mass_var {W : Weight n q} (hZ : 0 < mass W) (f : Weight n q) :
    mass W * var W f = ∑ x, W x * f x ^ 2 - (∑ x, W x * f x) ^ 2 / ∑ x, W x := by
  have hE : expect W f = (∑ x, W x * f x) / mass W := by
    unfold expect prob
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : mass W * var W f = ∑ x, W x * (f x - expect W f) ^ 2 := by
    unfold var
    rw [expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold prob
    rw [← mul_assoc, mul_div_cancel₀ _ hZ.ne']
  have h2 : ∑ x, W x * (f x - expect W f) ^ 2 = ∑ x, W x * f x ^ 2 -
      2 * expect W f * ∑ x, W x * f x + expect W f ^ 2 * ∑ x, W x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, hE]
  have : mass W ≠ 0 := hZ.ne'
  change _ + (_ / mass W) ^ 2 * mass W = _ - _ / mass W
  field_simp
  ring

/-- Values off the support do not matter. -/
theorem var_congr {W f g : Weight n q} (h : ∀ x, W x ≠ 0 → f x = g x) : var W f = var W g := by
  have hE : ∀ f g : Weight n q, (∀ x, W x ≠ 0 → f x = g x) → expect W f = expect W g := by
    intro f g h
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : W x = 0
    · simp [prob, hx]
    · rw [h x hx]
  unfold var
  rw [hE f g h]
  exact hE _ _ fun x hx => by rw [h x hx]

/-- A law on at most one point has no variance. -/
theorem var_subsingleton [Subsingleton (Coloring n q)] {W : Weight n q} (hZ : 0 < mass W)
    (f : Weight n q) : var W f = 0 := by
  have h0 := mass_var hZ f
  rcases isEmpty_or_nonempty (Coloring n q) with h | ⟨⟨x⟩⟩
  · simp [var, expect]
  have hs : ∀ g : Coloring n q → ℝ, ∑ y, g y = g x := fun g => by
    rw [Finset.sum_eq_single x (fun y _ hy => absurd (Subsingleton.elim y x) hy) (by simp)]
  have hx : 0 < W x := by simpa [mass, hs] using hZ
  rw [hs, hs, hs] at h0
  have : W x * f x ^ 2 - (W x * f x) ^ 2 / W x = 0 := by field_simp; ring
  rw [this] at h0
  exact (mul_eq_zero.mp h0).resolve_left hZ.ne'

/-- Variance is continuous in the weight wherever the mass is positive. -/
theorem var_continuousAt {K : ℝ → Weight n q} {e₀ : ℝ} (hK : ∀ x, ContinuousAt (fun e => K e x) e₀)
    (hZ : mass (K e₀) ≠ 0) (f : Weight n q) : ContinuousAt (fun e => var (K e) f) e₀ := by
  have hm : ContinuousAt (fun e => mass (K e)) e₀ := tendsto_finsetSum _ fun x _ => hK x
  have hp : ∀ x, ContinuousAt (fun e => prob (K e) x) e₀ := fun x => (hK x).div hm hZ
  have hE : ContinuousAt (fun e => expect (K e) f) e₀ :=
    tendsto_finsetSum _ fun x _ => (hp x).mul continuousAt_const
  exact tendsto_finsetSum _ fun x _ => (hp x).mul ((continuousAt_const.sub hE).pow 2)

/-- Extension of a function controlled on the support to a function controlled everywhere. -/
theorem extend_lip {X : Type*} [Fintype X] {ι : Type*} (J : Finset ι) (u : ι → X → ℝ) (P : X → Prop)
    (hP : ∃ x, P x) (W : X → ℝ) (hW : ∀ x y, P x → P y → |W x - W y| ≤ ∑ j ∈ J, |u j x - u j y|) :
    ∃ W' : X → ℝ, (∀ x, P x → W' x = W x) ∧
      ∀ x y, |W' x - W' y| ≤ ∑ j ∈ J, |u j x - u j y| := by
  let T : Finset X := Finset.univ.filter P
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let d : X → X → ℝ := fun x y => ∑ j ∈ J, |u j x - u j y|
  have tri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    simp only [d]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_sub_le _ _ _
  have symm : ∀ x y, d x y = d y x := fun x y =>
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  let W' : X → ℝ := fun x => T.inf' hT fun y => W y + d x y
  have one : ∀ x y, W' x ≤ W' y + d x y := by
    intro x y
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hT fun z => W z + d y z
    have h1 : W' x ≤ W z + d x z := Finset.inf'_le _ hz
    have h2 : W' y = W z + d y z := he
    linarith [tri x y z]
  refine ⟨W', fun x hx => ?_, fun x y => ?_⟩
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy => ?_)
    · have h1 : W' x ≤ W x + d x x :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      simpa [d] using h1
    · have := (abs_le.mp (hW x y hx (Finset.mem_filter.mp hy).2)).2
      simp only [d]
      linarith
  · rw [abs_le]
    have h1 := one x y
    have h2 := one y x
    rw [symm y x] at h2
    simp only [d] at h1 h2
    constructor <;> linarith

end
end Forest.NLT
