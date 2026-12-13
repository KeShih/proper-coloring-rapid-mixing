import Potts.Forest.BridgeFC
import Potts.Probe

/-! # Signed weighted forest curvature on one hard instance

The inequality (FC) of FLAGS.md §1:
`2 ‖L_H f‖² ≥ Σ_i (|L_i| - deg_H i) J_i` in counting measure, for positive
generic masses. The spare may be negative. This is the endpoint theorem
`Endpoint.Palette.weighted_bound` (as assembled in `Potts.Probe`)
transported to state coordinates.
-/

open Finset ColoringFiveQuarters

namespace Potts

open CubeCalc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fc (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Endpoint.Palette.Generic w)
    (f : (V → ℕ) → ℝ) :
    ∑ i, spare H L i * J H L w f i ≤ 2 * ∑ x ∈ Ω H L, gen H L w f x ^ 2 := by
  -- Live set `univ`; the pinning is irrelevant.
  let σ₀ : V → ℕ := fun _ => 0
  -- A lightest marked tree in every mode.
  have hex : ∀ k : Endpoint.Walsh.Mode (cubes H L σ₀),
      ∃ d ∈ Endpoint.Walsh.trees (cubes H L σ₀) k,
        ∀ e ∈ Endpoint.Walsh.trees (cubes H L σ₀) k, ∑ i ∈ d, w i ≤ ∑ i ∈ e, w i :=
    fun k => exists_min_image _ _ (Endpoint.Walsh.trees_nonempty _ k)
  choose c hc₁ hc₂ using hex
  have hc : Endpoint.Forest.Wins (Endpoint.Walsh.trees (cubes H L σ₀))
      (fun d => ∑ i ∈ d, w i) c := fun k => ⟨hc₁ k, hc₂ k⟩
  have h := Potts.Probe.weighted_curvature H L univ σ₀ w hw hg c hc (fun z => f z.val)
  rw [cost_eq hg f c hc] at h
  have hr : ∑ z, Endpoint.Forest.total (Endpoint.Walsh.rows (cubes H L σ₀))
      (Endpoint.Forest.slow (Endpoint.Walsh.rows (cubes H L σ₀))
        (Endpoint.Palette.mass H L univ σ₀ w) (fun z => f z.val)) z ^ 2 =
      ∑ x ∈ Ω H L, gen H L w f x ^ 2 := by
    simp only [total_eq]
    rw [sum_coe_sort (Endpoint.Pinning.pinned H L univ σ₀) (fun x => gen H L w f x ^ 2),
      pinned_univ]
  rw [hr] at h
  exact h

end

end Potts
