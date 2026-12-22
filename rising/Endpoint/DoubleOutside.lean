import Endpoint.MultiChargesOutside

/-! # The generator when the common endpoint color is outside the pair -/

open Finset ColoringFiveQuarters Endpoint.Palette.LeafEnergy

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {x y : V} (h : x ≠ y) (hxy : ¬ M.support.Adj x y) (L : V → Finset ℕ)
  (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ) (w : V → ℝ) {p : Finset ℕ}

theorem contract_outside (hp : p.card = 2) (g : (V → ℕ) → ℝ)
    (t : ↥(Ω (M.contract h hxy).support (contractList h L))) (ht : t.val ⟨x,h⟩ ∉ p) :
    (M.contract h hxy).doubleAction (contractList h L) τ (contractMass h w) p
      (fun u => g (u.val ∘ merge h)) t =
    M.doubleAction L σ w p (fun s => g s.val) (contractPull h hxy L t) := by
  rw [← mix_doubleAction, ← mix_doubleAction, contract_outside_mix h hxy L σ τ hp (factor w) g t ht]
  exact (mix_factor_image (expand h) _ _ _ (fun d => (sum_contractMass h w d).symm)
    p (fun u => g (u.val ∘ merge h)) t).symm

end Endpoint.Multi
