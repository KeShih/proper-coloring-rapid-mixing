import Optimal.Base

open Finset

noncomputable section

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
    {T : Finset (V → ℕ)} {s : Finset V} {α ρ : V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- Sitewise rescaling preserves the quadratic inequality for tilted weights. -/
theorem tiltSI_rescale (hT : T.Nonempty) (hsi : TiltSI T s α ρ) (w : V → ℕ → ℝ)
    (hp : ∀ i ∈ s, ∀ x ∈ T, 0 < w i (x i))
    (hr : ∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, α i * w i (x i) ≤ w i (y i)) :
    ∀ u : V → ℕ → ℝ,
      let g := fun x : V → ℕ => ∑ i ∈ s, u i (x i)
      let W := wt s w
      (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
        (∑ x ∈ T, W x * ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ T, W x) := by
  choose y hy hmax using fun i : V => exists_max_image T (fun x => w i (x i)) hT
  let M := fun i => w i (y i i)
  let v := fun i a => w i a / M i
  have hM : ∀ i ∈ s, 0 < M i := fun i hi => hp i hi (y i) (hy i)
  have hv : ∀ i ∈ s, ∀ x ∈ T, α i ≤ v i (x i) ∧ v i (x i) ≤ 1 := by
    intro i hi x hx
    exact ⟨(le_div_iff₀ (hM i hi)).2 (hr i hi (y i) (hy i) x hx),
      (div_le_one (hM i hi)).2 (hmax i x hx)⟩
  let C := ∏ i ∈ s, M i
  have hw (x : V → ℕ) : wt s w x = C * wt s v x := by
    unfold wt C
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i hi => (mul_div_cancel₀ _ (hM i hi).ne').symm
  intro u
  simp only [hw, mul_assoc, ← Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left (hsi v hv u) (sq_nonneg C) using 1 <;> first | rfl | ring

end Optimal
