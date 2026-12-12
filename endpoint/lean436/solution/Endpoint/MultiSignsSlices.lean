import Endpoint.MultiSignsModel
import Endpoint.DoublePull

/-! # The identification inequality on a single multigraph slice -/

open Finset ColoringFiveQuarters Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def charged (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ) (w : V → ℝ)
    (p : Finset ℕ) (f : ↥(Ω M.support L) → ℝ) (i : V) (s : ↥(Ω M.support L)) : ℝ :=
  mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (selectedRate w i) f s

variable {M : Multi V} {x y : V} (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
  (L : V → Finset ℕ) (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ)
  (w : V → ℝ) (p : Finset ℕ) (g : (V → ℕ) → ℝ)

/-- The loss incurred by identification at a single contracted coloring. -/
def loss (t : ↥(Ω (M.contract h hxy).support (contractList h L))) : ℝ :=
  2 * ((M.contract h hxy).doubleAction (contractList h L) τ (contractMass h w) p
    (fun u => g (u.val ∘ merge h)) t -
    M.doubleAction L σ w p (fun s => g s.val) (contractPull h hxy L t)) ^ 2 +
  2 * (charged (M.contract h hxy) (contractList h L) τ (contractMass h w) p
    (fun u => g (u.val ∘ merge h)) ⟨x,h⟩ t) ^ 2

/-- On each slice using the pair at both sites, the loss supported on
equal colorings is bounded by the two original charges. -/
def slices : Prop :=
  ∀ P : ↥(Ω M.support L) → ℝ, (∀ s, s.val x ≠ s.val y → P s = 0) →
    (∀ t, P (contractPull h hxy L t) = loss h hxy L σ τ w p g t) →
    ∀ j : M.Slice L σ, ({j.1.val.2.1,j.1.val.2.2} : Finset ℕ) = p →
    (∀ t, (lift j t).val x ∈ p ∧ (lift j t).val y ∈ p) →
    (∑ t, P (lift j t)) ≤
    ∑ t, ((charged M L σ w p (fun s => g s.val) x (lift j t)) ^ 2 +
      (charged M L σ w p (fun s => g s.val) y (lift j t)) ^ 2)

end

end Endpoint.Multi.Signs
