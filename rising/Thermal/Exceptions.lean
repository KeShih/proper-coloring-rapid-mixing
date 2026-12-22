import Thermal.Branches
/-! Corollary 1.1. Explicit zero decision, relative-error probability and a
polynomial bound on the number of fair bits in terms of the branch count. -/
open Finset
noncomputable section
namespace Thermal.Exceptions
variable {V : Type} [Fintype V] [DecidableEq V]

def exceptional (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (β : Sym2 V → ℚ) :=
  univ.filter fun i => ((L i).card : ℚ) < ∑ e ∈ G.incidenceFinset i, (1 - β e)

/-- The explicit dependence on the product of list lengths gives the
polynomial random-bit conclusion whenever this product is polynomially bounded.
No nonemptiness assumption is required, even on exceptional lists. -/
theorem corollary_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (β : Sym2 V → ℚ)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (η δ : ℚ) (hη : 0 < η) (hη1 : η < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    let S := exceptional G L β
    let R := ∏ i ∈ S, (L i).card
    (test G S L β = true ↔ 0 < Z G L β) ∧
    Estimate (bits G S L β η δ) (estimate G S L β η δ) (Z G L β) η δ ∧
    (bits G S L β η δ : ℝ) ≤ bitBound G L η δ R := by
  intro S R
  refine branches hβ (fun i hi => ?_) hη hη1 hd hd1
  exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))

end Thermal.Exceptions
#print axioms Thermal.Exceptions.corollary_1_1
