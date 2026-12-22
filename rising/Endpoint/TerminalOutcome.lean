import Endpoint.TerminalIndex
import Endpoint.RouteTerminal

/-! # Uniform terminal label masses after finite encoding -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.IndexedLaw

universe u

variable {W H P X U : Type u} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype X] [Fintype U]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
  {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  (D : IndexedLaw G q f p k₀ P X U)
  (hpost : ∀ h z (g : X → ℝ),
    (∑ t : U, if D.hist t = h ∧ D.pin t = z then D.joint.joint t * g (D.label t) else 0) =
      D.prob h z * finE (D.space h z) g)

include hpost

/-- Apply the posterior identity to the indicator of one legal label. -/
theorem uniform_outcome_eq (h : H) (z : P) (x : X) (hx : x ∈ D.space h z) :
    D.encode.outcomeMass ((h, Fintype.equivFin P z), Fintype.equivFin X x) =
      D.prob h z / (D.space h z).card := by
  let g := fun y : X => if y = x then (1 : ℝ) else 0
  have hg : finE (D.space h z) g = 1 / (D.space h z).card := by
    simp [finE, g, hx]
  have hval := hpost h z g
  rw [hg, ← mul_div_assoc, mul_one] at hval
  refine Eq.trans ?_ hval
  unfold TerminalLaw.outcomeMass Routing.load
  refine Eq.trans ?_ ((Fintype.equivFin U).symm.sum_comp (fun t =>
    if D.hist t = h ∧ D.pin t = z then D.joint.joint t * g (D.label t) else 0))
  apply sum_congr rfl
  intro t _
  simp only [TerminalLaw.outcome, encode,
    Prod.mk.injEq, Equiv.apply_eq_iff_eq, g, mul_ite, mul_one, mul_zero, ite_and]
  rfl

theorem uniform_outcome (z : H × Fin D.encode.pins) (l : Fin D.encode.labels)
    (hl : l ∈ D.encode.space z) :
    D.encode.probability z / (D.encode.space z).card ≤ D.encode.outcomeMass (z,l) := by
  obtain ⟨h,i⟩ := z
  change Fin (Fintype.card P) at i
  obtain ⟨z,rfl⟩ := (Fintype.equivFin P).surjective i
  simp only [encode, Equiv.symm_apply_apply] at hl
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hl
  refine le_of_eq ?_
  rw [Equiv.toEmbedding_apply, D.uniform_outcome_eq hpost h z x hx]
  simp only [encode, Equiv.symm_apply_apply, card_map]

end Endpoint.IndexedLaw
