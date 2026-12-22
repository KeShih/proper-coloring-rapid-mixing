import Endpoint.Tree

/-! # Counting inversions incident to a terminal coloring -/

open Finset Endpoint.Pinning

namespace Endpoint.TerminalForest

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin q)) (σ x : V → Fin q)

/-- A changed vertex and its new color determine an outgoing inversion. -/
theorem left_count :
    ((inversions G L univ σ).filter (fun e => e.1 = x)).card ≤ Fintype.card V * q := by
  let S := (inversions G L univ σ).filter (fun e => e.1 = x)
  have inv (e : ↥S) := mem_inversions.mp (mem_filter.mp e.property).1
  have ex (e : ↥S) : ∃ i, e.val.1 i ≠ e.val.2 i := by
    obtain ⟨⟨i, hi⟩⟩ := (inv e).2.1.connected.nonempty
    exact ⟨i, (mem_filter.mp hi).2⟩
  choose site hs using ex
  let code : ↥S → V × Fin q := fun e => (site e, e.val.2 (site e))
  have injective : Function.Injective code := by
    intro e e' he
    have hfirst := (mem_filter.mp e.property).2.trans (mem_filter.mp e'.property).2.symm
    obtain ⟨hi, hc⟩ := Prod.mk.inj he
    rw [← hi] at hc
    have hflip := (inv e').2
    rw [← hfirst] at hflip
    exact Subtype.ext (Prod.ext hfirst
      (treeFlip_unique (inv e).1.1 (inv e).1.2 (inv e').1.2 (inv e).2 hflip
        (mem_univ _) (hs e) hc))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective code injective

/-- Swapping endpoints injects incoming inversions into the outgoing ones. -/
theorem right_count :
    ((inversions G L univ σ).filter (fun e => e.2 = x)).card ≤ Fintype.card V * q := by
  refine le_trans ?_ (left_count G L σ x)
  exact card_le_card_of_injOn Prod.swap
    (fun _ he => mem_filter.mpr ⟨swap_inversion (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
    (fun _ _ _ _ h => by simpa using congrArg Prod.swap h)

end Endpoint.TerminalForest
