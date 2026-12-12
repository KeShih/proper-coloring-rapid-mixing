import Endpoint.MultiAssembly
import Endpoint.MultiChargesMix
import Endpoint.DoubleBefore
import Endpoint.DoubleClassify

/-! # Reduction to unconstrained functions on the remaining coordinates -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ) (v : V)

local notation "Y" => {i : V // i ≠ v}
local notation "X" => {s // s ∈ Ω M.support L}
local notation "π" => (M.project L v)

/-- Off the image of projection, the value of the potential is immaterial.
Generic masses on the remaining coordinates uniquely determine all winners. -/
theorem atVertex_of_penalty
    (h : ∀ w : V → ℝ, w v = 0 → (∀ i, i ≠ v → 0 < w i) →
      (∀ d e : Finset V, v ∉ d → v ∉ e → (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e) →
      ∀ (g : (Y → ℕ) → ℝ) (z : X → ℝ), (∀ j, ∑ s ∈ fiber π j, z s = 0) →
        let f := fun s : X => g (offCenter v s).val
        let a := slow (M.rows L σ) (M.weight L σ w) f
        M.penalty L σ w f ≤ 2 * (∑ s, (total (M.rows L σ) a s + z s) ^ 2) -
          ∑ j, 2 * M.spare L v / (fiber π j).card * ∑ s ∈ fiber π j, (z s) ^ 2) :
    M.AtVertex L σ v := by
  intro w hw hp hu d hd u z hz
  let g : (Y → ℕ) → ℝ := fun y => if hy : y ∈ M.deleted L v then u ⟨y, hy⟩ else 0
  have hg : u ∘ π = fun s : X => g (offCenter v s).val := by
    funext s
    change u (π s) = g (π s).val
    simp only [g, dif_pos (π s).property]
  have hc (k) : d k = chooseMin w (M.trees L σ k) :=
    (M.chooseMin_eq L σ v w hw hu d hd k).symm
  simp_rw [hc, hg]
  exact h w hw hp hu g z hz

theorem penalty_bound {w : V → ℝ} (h : M.Bound L σ w) (f : X → ℝ) :
    let b := slow (M.rows L σ) (M.weight L σ w) f
    M.penalty L σ w f ≤ 2 * ∑ x, total (M.rows L σ) b x ^ 2 :=
  M.chosen_bound L σ h f

end Endpoint.Multi
